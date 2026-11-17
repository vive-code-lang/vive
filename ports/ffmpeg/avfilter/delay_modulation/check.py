"""Compare registered modulated audio delays against the pinned FFmpeg executables."""
import argparse
import math
from pathlib import Path
import struct
import subprocess


PCM = {"s16": "h", "s32": "i", "f32": "f", "f64": "d"}
PLANAR = {"s16": "s16p", "s32": "s32p", "f32": "fltp", "f64": "dblp"}


def audio(fmt, channels, length):
    kind = PCM[fmt]
    data = bytearray()
    for n in range(length):
        for ch in range(channels):
            value = math.sin(n * .251 + ch) * .46 + math.cos(n * .017 - ch * .2) * .31
            if kind in ("h", "i"):
                value = round(value * (1 << (8 * struct.calcsize(kind) - 1)))
            data.extend(struct.pack("<" + kind, value))
    return data


def render(exe, fmt, layout, channels, size, graph, dest, split, data):
    chain = f"aformat=sample_fmts={layout},asetnsamples=n={size}:p=0"
    if split:
        filters = ["-filter_complex", f"[0:a]{chain},asplit[a][b];[a]{graph}[out];[b]anullsink",
                   "-map", "[out]"]
    else:
        filters = ["-af", chain + "," + graph]
    cmd = [exe, "-nostdin", "-v", "error", "-filter_threads", "1", "-filter_complex_threads", "1",
           "-f", fmt + "le", "-ar", "8000", "-ac", str(channels), "-i", "pipe:0", *filters,
           "-c:a", "pcm_" + fmt + "le", "-f", dest, "pipe:1"]
    return subprocess.run(cmd, input=data, capture_output=True)


def cases(filters):
    if "aphaser" in filters:
        for fmt, planar in PLANAR.items():
            for layout in (planar, planar[:-1]):
                for wave in ("t", "s"):
                    yield fmt, layout, 3, 47, f"aphaser=in_gain=.3:out_gain=.7:delay=3:decay=.55:speed=2:type={wave}", wave == "t"
            if fmt.startswith("s"):
                yield fmt, planar, 2, 19, "aphaser=in_gain=1:out_gain=1e9:delay=1:decay=.96:speed=2", True
        yield "f32", "fltp", 10, 17, "aphaser=delay=.063:speed=2", True
    if "flanger" in filters:
        for wave in ("triangular", "sinusoidal"):
            for interp in ("linear", "quadratic"):
                gain = "-73" if interp == "linear" else "62"
                yield "f64", "dblp", 4, 23, f"flanger=delay=3.4:depth=7.1:regen={gain}:width=67:speed=7:shape={wave}:phase=37:interp={interp}", wave == "triangular"
        yield "f64", "dblp", 10, 71, "flanger=delay=0:width=100:phase=100:speed=5", True
    if "chorus" in filters:
        for config in ("7:.34:4:2", "-1|38:.26|.17:5|6:3|1", "343.5|17|25:.26|.17|.11:5|9|6:4|2|7"):
            for split in (False, True):
                yield "f32", "fltp", 2, 67, "chorus=.55:.73:" + config, split
        yield "f32", "fltp", 10, 41, "chorus=.5:.5:7||15:.2||.1|.3:5|9:4|2", True
        yield "f32", "fltp", 2, 31, "chorus=.5:.5:||0x1.cp2||invalid|15ms|:.2||bad|.3:5|9:4|2", False


def check(stock, selected, filters):
    pairs = 0
    records = 0
    for fmt, layout, channels, size, graph, split in cases(filters):
        data = audio(fmt, channels, 4141)
        for dest in (fmt + "le", "framecrc"):
            expected, observed = (render(exe, fmt, layout, channels, size, graph, dest, split, data)
                                  for exe in (stock, selected))
            for result in (expected, observed):
                if result.returncode:
                    raise RuntimeError(f"{graph}: {result.stderr.decode()}")
            if expected.stdout != observed.stdout:
                differing = next((i for i, (x, y) in enumerate(zip(expected.stdout, observed.stdout)) if x != y),
                                 min(len(expected.stdout), len(observed.stdout)))
                raise ValueError(f"{fmt} ({layout}), {graph}, {dest}, split={split}: mismatch at byte {differing}")
            if dest == "framecrc":
                rows = [line for line in observed.stdout.splitlines() if line.startswith(b"0,")]
                if not rows:
                    raise ValueError(f"{graph}: missing frame records")
                records += len(rows)
            elif len(observed.stdout) < len(data) or observed.stdout == data:
                raise ValueError(f"{graph}: missing transformed samples")
            pairs += 1
    errors = []
    if "aphaser" in filters:
        errors.append(("aphaser=delay=0", b"delay is too small"))
    if "chorus" in filters:
        errors += [("chorus", b"must be set"), ("chorus=.5:.5:abc:zz:xx:empty", b"At least one"),
                   ("chorus=.5:.5:1|2:.5:.4:1", b"must be same"),
                   ("chorus=delays=7:decays=.3:speeds=5", b"must be set"),
                   ("chorus=delays=:decays=:speeds=:depths=", b"At least one"),
                   ("chorus=.5:.5:7|15:.2|.3|.4:5|9|7:4|2|3", b"must be same")]
    for graph, message in errors:
        expected, observed = (render(exe, "f32", "fltp", 1, 16, graph, "f32le", False, audio("f32", 1, 10))
                              for exe in (stock, selected))
        if (not expected.returncode or expected.returncode != observed.returncode or
                expected.stdout != observed.stdout or message not in expected.stderr or message not in observed.stderr):
            raise ValueError(f"{graph}: expected matching refusal containing {message!r}")
    if "chorus" in filters:
        # The original reads an uninitialized or out-of-bounds tap decay here.
        short = "chorus=.5:.5:7|15:.3:4|5:3|3"
        observed = render(selected, "f32", "fltp", 2, 16, short, "f32le", False, audio("f32", 2, 32))
        if not observed.returncode or observed.stdout or b"must be same" not in observed.stderr:
            raise ValueError("chorus: missing tap decay passed configuration")
    print(f"{pairs} identical PCM/FRAMECRC outputs, {records} matching frame records, {len(errors)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--filters", nargs="+", default=("aphaser", "flanger", "chorus"))
    args = parser.parse_args()
    check(args.stock, args.selected, args.filters)
