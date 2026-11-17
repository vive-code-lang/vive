"""Compare registered all-pass decorrelation, multichannel slices and delay lines."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile


def audio(channels, count, specials):
    out = bytearray()
    for n in range(count):
        for ch in range(channels):
            if n < 5:
                bits = (0x3ff0000000000000, 0, 1, 0x8000000000000001, 0x8000000000000000)[n]
                raw = struct.pack("<Q", bits)
            elif specials and n == 89 + ch:
                bits = (0x7ff8000000000025, 0xfff0000000000011, 0x7ff0000000000000, 0xfff0000000000000)[ch % 4]
                raw = struct.pack("<Q", bits)
            else:
                raw = struct.pack("<d", math.sin((n + ch) * .39) + math.cos((n - ch) * .17))
            out += raw
    return out


def render(path, data, rate, channels, graph, mux, threads, auto=True):
    args = [path, "-nostdin", "-v", "error", "-filter_threads", str(threads)]
    if not auto:
        args += ["-noauto_conversion_filters"]
    return subprocess.run([*args, "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-f", mux, "pipe:1"], input=data, capture_output=True)


def check(stock, selected):
    comparisons = samples = frames = 0
    count = 463
    for channels, rate, size, seed, stages, threads, special, timeline in (
            (1, 8, 1, 0, 1, 1, False, False),
            (2, 800, 7, 42, 6, 2, False, False),
            (2, 44100, 61, 73, 8, 4, False, True),
            (3, 48000, 27, 4294967295, 1, 1, True, False),
            (10, 48000, 16, 4831961, 16, 4, True, True),
            (2, 192000, 55, 21, 4, 1, False, False)):
        data = audio(channels, count, special)
        graph = f"aformat=sample_fmts=dblp,asetnsamples=n={size}:p=0,adecorrelate=seed={seed}:stages={stages}"
        if timeline:
            graph += ":enable='not(between(n,2,4))'"
        for mux in ("f64le", "framecrc"):
            results = [render(path, data, rate, channels, graph, mux, threads) for path in (stock, selected)]
            for r in results:
                if r.returncode:
                    raise RuntimeError(r.stderr.decode())
            a, b = [r.stdout for r in results]
            if a != b:
                at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{rate} Hz, {channels} channels, {graph}, {mux}: differ at {at}, {a[at:at+8].hex()}/{b[at:at+8].hex()}")
            if mux == "f64le":
                if len(a) != count * channels * 8:
                    raise ValueError("unexpected sample count")
                samples += len(a) // 8
            else:
                records = sum(line.startswith(b"0,") for line in a.splitlines())
                if records != (count + size - 1) // size:
                    raise ValueError(f"{graph}: unexpected frame boundaries")
                frames += records
            comparisons += 1
    for graph, auto in (("adecorrelate=stages=0", True), ("adecorrelate=seed=-2", True), ("adecorrelate", False)):
        results = [render(exe, audio(2, 32, False), 48000, 2, graph, "f64le", 1, auto) for exe in (stock, selected)]
        if not results[0].returncode or results[1].returncode != results[0].returncode or any(r.stdout for r in results):
            raise ValueError(f"{graph} auto={auto}: expected matching refusal")
    print(f"adecorrelate: {comparisons} exact PCM/framecrc outputs, {samples} samples, {frames} frames, 3 refusals")


def check_live(stock, selected):
    from upstream.api_client import build_test_client
    with tempfile.TemporaryDirectory() as tmp:
        outputs = []
        for i, exe in enumerate((stock, selected)):
            client = build_test_client(exe.resolve().parent, Path(__file__).resolve().with_name("live.c"), Path(tmp) / str(i))
            outputs.append(subprocess.check_output([client]))
    if outputs[0] != outputs[1] or len(outputs[0]) != 4 * 509 * 8:
        at = next((i for i, (x, y) in enumerate(zip(*outputs)) if x != y), None)
        raise ValueError(f"registered rounding output differed at byte {at}, lengths {[len(x) for x in outputs]}")
    print("adecorrelate: four rounding modes on held frames matched, random seed replay and failed allocation cleanup passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--native", action="store_true")
    args = p.parse_args()
    check(args.stock, args.selected)
    if args.native:
        check_live(args.stock, args.selected)
