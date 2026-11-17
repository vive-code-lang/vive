"""Compare the registered compressor and gate filters with a stock FFmpeg build."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from avfilter.audio_mix.qualify import build_driver, run_driver
from avfilter.linked_tests import compare_linked_output

FILTERS = ("acompressor", "sidechaincompress", "agate", "sidechaingate")


def pcm(channels, length, stream, special=False):
    rng = random.Random(19 + stream)
    data = bytearray()
    levels = (0.019, 0.11, 0.22, 0.47, 0.95, 0.02, 0.32)
    exceptional = (0, 1 << 63, 1, 0x7ff0000000000000, 0xfff0000000000000,
                   0x7ff800000000001d, 0xfff000000000003b)
    for i in range(length):
        for ch in range(channels):
            if special and i >= length - len(exceptional):
                data.extend(struct.pack("<Q", exceptional[(i + ch + 2 * stream) % len(exceptional)]))
            else:
                level = levels[(i // 17 + stream + ch) % len(levels)]
                data.extend(struct.pack("<d", level * rng.uniform(-1., 1.)))
    return data


def graph(name, count, options, *, command="", fmt="dbl"):
    stems = [f"[{i}:a]aresample=osf={fmt},asetnsamples=n=13:p=0{command if i == 0 else ''}[i{i}]"
             for i in range(count)]
    inputs = "".join(f"[i{i}]" for i in range(count))
    return ";".join([*stems, f"{inputs}{name}={options},aresample=osf=dbl[out]"])


def render(exe, inputs, program, mux):
    args = [exe, "-nostdin", "-nostats", "-v", "error", "-filter_complex_threads", "1", "-noauto_conversion_filters"]
    for path, channels in inputs:
        args.extend(("-f", "f64le", "-ar", "48000", "-ac", str(channels), "-i", str(path)))
    return subprocess.run([*args, "-filter_complex", program, "-map", "[out]", "-c:a", "pcm_f64le",
                           "-f", mux, "pipe:1"], capture_output=True)


def sample_difference(a, b):
    word = next((i for i in range(0, min(len(a), len(b)), 8) if a[i:i + 8] != b[i:i + 8]),
                min(len(a), len(b)))
    return f"sample word {word // 8}: {a[word:word + 8][::-1].hex()} != {b[word:word + 8][::-1].hex()}"


def pair(exes, inputs, program, mux, *, refuse=None):
    a, b = (render(exe, inputs, program, mux) for exe in exes)
    if refuse:
        if not a.returncode or a.returncode != b.returncode or any(p.stdout or refuse not in p.stderr for p in (a, b)):
            raise ValueError(f"{program}: expected {refuse!r}, got {a.stderr!r} and {b.stderr!r}")
        return
    for p in (a, b):
        if p.returncode:
            raise RuntimeError(f"{program}: {p.stderr.decode()}")
    if a.stdout != b.stdout:
        detail = sample_difference(a.stdout, b.stdout) if mux == "f64le" else "FRAMECRC differs"
        raise ValueError(f"{program}: {detail}")
    return a.stdout


def public_commands(exes, work):
    outputs = frames = refusals = 0
    length = 179
    for name in FILTERS:
        gate = name.endswith("gate")
        dual = name.startswith("sidechain")
        for mode, knee, link, detection, channels, sc, special in (
            ("downward", 1, "average", "peak", 1, 2, False),
            ("downward", 5, "maximum", "rms", 2, 1, False),
            ("upward", 3, "average", "rms", 6, 3, False),
            ("upward", 1, "maximum", "peak", 2, 3, True),
        ):
            layouts = (channels, sc) if dual else (channels,)
            inputs = [(work / f"input{i}.pcm", ch) for i, ch in enumerate(layouts)]
            for i, (path, ch) in enumerate(inputs):
                path.write_bytes(pcm(ch, length, i, special))
            opts = (f"mode={mode}:knee={knee}:link={link}:detection={detection}:attack=.17:release=2.1:"
                    f"level_in=1.2:level_sc=1.7:ratio=4.2:threshold=.19:makeup=1.3:"
                    + ("range=.04" if gate else "mix=.71"))
            program = graph(name, len(inputs), opts)
            raw = pair(exes, inputs, program, "f64le")
            if len(raw) != length * channels * 8:
                raise ValueError(f"{name}: unexpected number of samples")
            crc = pair(exes, inputs, program, "framecrc")
            frames += sum(line.startswith(b"0,") for line in crc.splitlines())
            outputs += 2
            if mode == "downward" and knee == 5:
                # A compressor rebuilds its curve after a command. A gate preserves
                # the configured curve and still applies live level and mode changes.
                threshold = f",asendcmd=c='0.0006 {name} threshold .08'"
                change = pair(exes, inputs, graph(name, len(inputs), opts, command=threshold), "f64le")
                if (change == raw) != gate:
                    raise ValueError(f"{name}: unexpected threshold update behavior")
                outputs += 1
                commands = (f",asendcmd=c='0.0006 {name} threshold .08;0.0012 {name} level_in .5;"
                            f"0.0018 {name} mode upward;0.0024 {name} detection peak'")
                changed = pair(exes, inputs, graph(name, len(inputs), opts, command=commands), "f64le")
                if changed == raw:
                    raise ValueError(f"{name}: commands did not affect the output")
                outputs += 1
                if gate:
                    active = opts + ":enable='not(between(n,2,5))'"
                    bypass = pair(exes, inputs, graph(name, len(inputs), active), "f64le")
                    if bypass == raw:
                        raise ValueError(f"{name}: disabled interval had no effect")
                    outputs += 1
        if gate:
            # An infinite detector creates a NaN gain. The other channels
            # carry their own NaNs when the gain is applied.
            main = work / "exceptional-main.pcm"
            main.write_bytes(struct.pack("<4Q", 0xfff0000000000000, 0x7ff8000000000021,
                                         0xfff8000000000022, 0xfff0000000000023))
            inputs = [(main, 4)]
            if dual:
                side = work / "infinite-detector.pcm"
                side.write_bytes(struct.pack("<Q", 0x7ff0000000000000))
                inputs.append((side, 1))
            opts = "mode=upward:detection=peak:link=maximum:attack=.01:release=.01:threshold=.2:knee=1:ratio=4"
            raw = pair(exes, inputs, graph(name, len(inputs), opts), "f64le")
            if len(raw) != 32:
                raise ValueError(f"{name}: missing exceptional detector frame")
            outputs += 1
        if dual:
            # A full SIMD group and one remaining channel can choose different
            # NaN payloads when both the source and detector gain have one.
            main = work / "wide-main.pcm"
            values = [0x7ff8000000000040 | i | ((i & 1) << 63) for i in range(9)]
            main.write_bytes(struct.pack("<9Q", *values))
            side = work / "infinite-detector.pcm"
            side.write_bytes(struct.pack("<Q", 0x7ff0000000000000))
            inputs = [(main, 9), (side, 1)]
            mode = "upward" if gate else "downward"
            opts = f"mode={mode}:detection=peak:attack=.01:threshold=.2:knee=1:ratio=4"
            raw = pair(exes, inputs, graph(name, 2, opts), "f64le")
            if len(raw) != 9 * 8:
                raise ValueError(f"{name}: missing wide exceptional frame")
            outputs += 1
        for fmt in ("flt", "dblp"):
            pair(exes, inputs, graph(name, len(inputs), "ratio=3", fmt=fmt), "f64le", refuse=b"common format")
            refusals += 1
    print(f"{outputs} identical PCM/FRAMECRC outputs, {frames} frame records, {refusals} matching format refusals")


def public_schedule(exes, work):
    cases = []
    for name in FILTERS:
        dual = name.startswith("sidechain")
        for ch, parts in ((1, ("43:5", "75:11")), (2, ("74:13", "41:7")),
                          (6, ("61:19", "61:5")), (2, ("0:3", "11:5")), (1, ("17:3", "0:5"))):
            cases.append((name, "dbl", ch, "link=maximum:detection=peak:ratio=5:attack=.19",
                          0, "native", "stream", *(parts if dual else parts[:1])))
        for rounding in ("nearest", "down", "up", "zero"):
            for mode in ("upward", "downward"):
                opts = f"mode={mode}:threshold=.81:ratio=3.7:attack=.3:release=1.8:knee=3:makeup=1.2"
                parts = ("59:6", "61:9") if dual else ("59:6",)
                cases.append((name, "dbl", 2, opts, 0, "native", rounding, *parts))
    results = [run_driver(build_driver(exe.parent, work / ("api-" + str(i))), cases)
               for i, exe in enumerate(exes)]
    frames = 0
    for case, left, right in zip(cases, *results):
        a, b = left.splitlines(), right.splitlines()
        if a != b:
            turn = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            if turn < min(len(a), len(b)):
                x, y = a[turn].split(), b[turn].split()
                if x[0] == b"frame" and x[:-1] == y[:-1]:
                    detail = sample_difference(bytes.fromhex(x[-1].decode()), bytes.fromhex(y[-1].decode()))
                    raise ValueError(f"{case}: output {turn}, {detail}")
            raise ValueError(f"{case}: public graph differs at output {turn}")
        if not a[-1].startswith(b"eof ") or (len(a) == 1) != any(feed.startswith("0:") for feed in case[7:]):
            raise ValueError(f"{case}: unexpected empty graph or missing EOF")
        frames += len(a) - 1
    print(f"{len(cases)} matching public graphs, {frames} frames with PTS, duration and EOF turns")


def check(stock, vive):
    exes = (stock.resolve(), vive.resolve())
    with tempfile.TemporaryDirectory() as tmp:
        public_commands(exes, Path(tmp))
        public_schedule(exes, Path(tmp))
    compare_linked_output(*exes, Path(__file__).with_name("check_graph.c"), 10 * (79 * 8 + 2 * 4))
    print("10 matching writable and retained-frame runs, including FP status flags and four rounding modes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    check(args.stock, args.candidate)
