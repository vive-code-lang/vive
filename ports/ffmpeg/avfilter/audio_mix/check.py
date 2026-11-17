"""Compare registered audio mixer frame boundaries, timestamps and sample bytes."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import tempfile


def write_pcm(path, width, channels, frames, seed, special):
    rng = random.Random(seed)
    form = "<f" if width == 4 else "<d"
    data = bytearray()
    for i in range(frames * channels):
        data.extend(struct.pack(form, rng.uniform(-1, 1)))
    if special:
        sign = 1 << (width * 8 - 1)
        fraction = 23 if width == 4 else 52
        inf = sign - (1 << fraction)
        qnan = inf | (1 << (fraction - 1))
        payload = seed | (sign if seed & 1 else 0)
        for i, bits in enumerate((sign, 0, 1, inf, qnan | payload, inf | sign, inf | payload)):
            offset = (frames // 2 + i) * channels * width
            data[offset:offset + width] = bits.to_bytes(width, "little")
    path.write_bytes(data)


def run(exe, pcm, channels, paths, graph, dest, auto=True, cpu=None):
    args = [exe, "-v", "error", "-nostdin", "-filter_complex_threads", "1"]
    if cpu is not None:
        args += ["-cpuflags", cpu]
    if not auto:
        args.append("-noauto_conversion_filters")
    for path in paths:
        args += ["-f", pcm, "-ar", "48000", "-ac", str(channels), "-i", path]
    args += ["-filter_complex", graph, "-map", "[out]", "-c:a", "pcm_" + pcm, "-f", dest, "pipe:1"]
    return subprocess.run(args, capture_output=True)


def graph_for(fmt, lens, mode, shift):
    inputs = [f"[{i}:a]asetnsamples=n={n}:p=0,asetpts=PTS+{shift},aformat=sample_fmts={fmt}[i{i}]"
              for i, n in enumerate(lens)]
    names = "".join(f"[i{i}]" for i in range(len(lens)))
    # File demuxers feed the graph from independent threads. Repacketize its
    # output for stable CLI FRAMECRC records; qualify.c checks the original
    # frame boundaries under a reproducible input schedule.
    return ";".join([*inputs, f"{names}{mode},asetnsamples=n=11:p=0[out]"])


def compare(stock, selected, pcm, channels, paths, graph, dest, cpu=None):
    baseline, candidate = (run(exe, pcm, channels, paths, graph, dest, cpu=cpu) for exe in (stock, selected))
    for result in (baseline, candidate):
        if result.returncode:
            raise RuntimeError(f"{graph}: {result.stderr.decode()}")
    if not baseline.stdout:
        raise ValueError(f"{graph}: empty reference output")
    if candidate.stdout != baseline.stdout:
        mismatch = next((i for i, (a, b) in enumerate(zip(baseline.stdout, candidate.stdout)) if a != b),
                        min(len(baseline.stdout), len(candidate.stdout)))
        raise ValueError(f"{graph}: {dest} differs at byte {mismatch} (CPU flags {cpu or 'native'})")
    return baseline.stdout


def weighted_cases(stock, selected, root):
    pairs = frames = 0
    for width, fmt in ((4, "fltp"), (8, "dbl")):
        pcm = f"f{width * 8}le"
        paths = [root / f"weight{i}" for i in range(3)]
        for i, path in enumerate(paths):
            write_pcm(path, width, 2, 73, 100 + i, False)
        for duration, transition, weights, normalize in (
            ("longest", "0.0005", "2|-3|0.25", 1),
            ("shortest", "0", "0|-0.5|4", 1),
            ("first", "1", "-2|0.125", 0),
        ):
            mode = f"amix=inputs=3:duration={duration}:dropout_transition={transition}:weights={weights}:normalize={normalize}"
            graph = graph_for(fmt, (7, 3, 11), mode, 0)
            for dest in (pcm, "framecrc"):
                data = compare(stock, selected, pcm, 2, paths, graph, dest)
                if dest == "framecrc":
                    frames += sum(line.startswith(b"0,") for line in data.splitlines())
                pairs += 1
        for count, command in ((1, ""), (2, "asendcmd=c='0.0002 amix weights 2|3;0.0005 amix normalize 0',")):
            original = graph_for(fmt, (4,) * count, f"amix=inputs={count}", 0)
            graph = original.replace("asetpts=", command + "asetpts=", 1)
            changed = compare(stock, selected, pcm, 2, paths[:count], graph, pcm)
            if command and changed == run(stock, pcm, 2, paths[:count], original, pcm).stdout:
                raise ValueError("runtime weight and normalization changes did not affect the samples")
            pairs += 1
        for normalized, cpu in ((1, None), (0, None), (0, "0")):
            graph = graph_for(fmt, (7,), f"amix=inputs=1:weights=nan(0x4234567800000):normalize={normalized}", 0)
            compare(stock, selected, pcm, 2, paths[:1], graph, pcm, cpu)
            pairs += 1
    return pairs, frames


def check(stock, selected, root, filters):
    pairs = frames = refused = 0
    for width in (4, 8):
        pcm = f"f{width * 8}le"
        for layout in ("packed", "planar"):
            fmt = ("flt" if width == 4 else "dbl") + ("p" if layout == "planar" else "")
            for channels, lengths, partition in ((1, (83, 53), (13, 7)), (2, (45, 83), (1, 11)),
                                                  (10, (101, 101), (16, 17))):
                files = [root / f"{i}.pcm" for i in range(2)]
                for mode in filters:
                    for i, path in enumerate(files):
                        length = lengths[0] if mode == "amix" else lengths[i]
                        write_pcm(path, width, channels, length, i + 13, False)
                    graph = graph_for(fmt, partition, mode, 13)
                    for dest in (pcm, "framecrc"):
                        output = compare(stock, selected, pcm, channels, files, graph, dest)
                        if dest == pcm and mode == "amultiply":
                            if len(output) != channels * min(lengths) * width:
                                raise ValueError(f"{graph}: product extends past a stream's end")
                        if dest == "framecrc":
                            frames += sum(line.startswith(b"0,") for line in output.splitlines())
                        pairs += 1
            for i, path in enumerate(files):
                write_pcm(path, width, 2, 37, i + 13, True)
            for mode in filters:
                for cpu in ((None, "0") if mode == "amultiply" else (None,)):
                    compare(stock, selected, pcm, 2, files, graph_for(fmt, (7, 5), mode, 0), pcm, cpu)
                    pairs += 1
    # Each public filter requires the same negotiated sample format on all inputs.
    for mode in filters:
        graph = f"[0:a]aformat=sample_fmts=flt[a];[1:a]aformat=sample_fmts=dbl[b];[a][b]{mode}[out]"
        results = [run(exe, "f32le", 2, files, graph, "f32le", auto=False) for exe in (stock, selected)]
        if any(r.returncode == 0 or r.stdout or b"formats" not in r.stderr for r in results):
            raise ValueError(f"{graph}: expected an incompatible-format refusal")
        if results[0].returncode != results[1].returncode:
            raise ValueError(f"{graph}: inconsistent refusal status")
        refused += 1
    if "amix" in filters:
        extra_pairs, extra_frames = weighted_cases(stock, selected, root)
        pairs += extra_pairs
        frames += extra_frames
    print(f"{pairs} byte-identical PCM/FRAMECRC outputs, {frames} frame records, {refused} negotiation refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--filters", nargs="+", default=["amultiply", "amix"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock, args.selected, Path(tmp), args.filters)
