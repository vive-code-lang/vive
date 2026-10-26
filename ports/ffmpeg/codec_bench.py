"""Time the same AVCodec API harness against stock and Vive-substituted FFmpeg."""

import argparse
import csv
import json
import math
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import sys

PORT = Path(__file__).resolve().parent
sys.path.insert(0, str(PORT))
from fixtures import CACHE, RELEASE, REVISION, bench_input, compare_bytes

CASES = [(direction, law) for direction in ("encode", "decode") for law in ("mulaw", "alaw")]


def run(args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout.strip()


def link(builds, output, name, cc):
    build = builds / name
    source = builds / ("src-" + name)
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    binary = output / ("codec-bench-" + name)
    cmd = [*cc, "-std=c11", "-O3", "-I" + str(build), "-I" + str(source), PORT / "codec_bench.c",
           build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a"]
    if name == "vive":
        cmd += ["-L" + str(builds / "link")]
    for lib in ("avcodec", "avutil"):
        cmd += shlex.split(config["EXTRALIBS-" + lib])
    run([*cmd, "-o", binary])
    return binary


def benchmark(args):
    if sys.byteorder != "little":
        raise ValueError("the S16LE corpus requires a little-endian AV_SAMPLE_FMT_S16 host")
    if len(set(args.packet_sizes)) != len(args.packet_sizes) or min(args.packet_sizes) < 1:
        raise ValueError("packet sizes must be distinct and positive")
    if args.blocks < 2 or args.blocks % 2 or args.cycles < 1:
        raise ValueError("use an even number of blocks and a positive number of cycles")
    builds = args.builds.resolve()
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    cc = shlex.split(os.environ.get("CC", "cc"))
    binaries = {name:link(builds, output, name, cc) for name in ("stock", "vive")}
    # Every pass covers complete nonmonotone periods and contains only full packets.
    frames = math.lcm(65536, *args.packet_sizes)
    cases = [(op, law, n) for op, law in CASES for n in args.packet_sizes]
    corpus = {}
    for fmt in ("s16le", "mulaw", "alaw"):
        corpus[fmt] = output / (fmt + ".input")
        corpus[fmt].write_bytes(bench_input(fmt, frames))

    def invoke(name, case, cycles, dest=None):
        direction, law, size = case
        cmd = [binaries[name], direction, "pcm_" + law, str(size), str(cycles),
               corpus["s16le" if direction == "encode" else law]]
        if dest:
            cmd.append(dest)
        ns, packets, samples = map(int, run(cmd).split())
        if packets != frames // size * cycles or samples != frames * cycles:
            raise ValueError(f"{case}: actual {packets} packets, {samples} samples")
        return ns, packets, samples

    for case in cases:
        direction, law, size = case
        dest = {name:output / f"{direction}-{law}-{size}.{name}" for name in binaries}
        for name in binaries:
            invoke(name, case, 0, dest[name])
        actual, expected = (dest[name].read_bytes() for name in ("vive", "stock"))
        if len(actual) != frames * (1 if direction == "encode" else 2):
            raise ValueError(f"{case}: wrong output byte count {len(actual)}")
        compare_bytes(str(case), actual, expected)
        for path in dest.values():
            path.unlink()

    metadata = {"ffmpeg_release":RELEASE, "ffmpeg_commit":REVISION, "platform":platform.platform(),
                "arch":platform.machine(), "cc":run([*cc, "--version"]).splitlines()[0],
                "frames_per_corpus":frames, "packet_sizes":args.packet_sizes, "blocks":args.blocks,
                "cycles_per_sample":args.cycles, "controls":"one thread; one untimed warm corpus; balanced stock/Vive order; clocks inside AVCodec process",
                "binary_bytes":{name:{"harness":binary.stat().st_size,
                                      "ffmpeg":(builds / name / "ffmpeg").stat().st_size}
                                for name, binary in binaries.items()}}
    if sys.platform == "darwin":
        hardware = run(["system_profiler", "-detailLevel", "mini", "SPHardwareDataType"])
        metadata["hardware"] = [line.strip() for line in hardware.splitlines()
                                if line.strip().startswith(("Chip:", "Total Number of Cores:", "Memory:"))]
    (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(f"Verified {len(cases)} complete outputs of {frames:,} samples each.", flush=True)
    if args.prepare_only:
        return

    rng = random.Random(711)
    measurements = {case:[] for case in cases}
    with (output / "timings.tsv").open("w", newline="") as f:
        rows = csv.writer(f, delimiter="\t")
        rows.writerow(("block", "position", "direction", "law", "packet_samples", "implementation",
                       "nanoseconds", "packets", "samples"))
        for block in range(args.blocks):
            order = cases.copy()
            rng.shuffle(order)
            for case in order:
                pair = ["stock", "vive"]
                if (block + cases.index(case)) % 2:
                    pair.reverse()
                result = {}
                for position, name in enumerate(pair, 1):
                    ns, packets, samples = invoke(name, case, args.cycles)
                    rows.writerow((block, position, *case, name, ns, packets, samples))
                    result[name] = ns
                measurements[case].append(result)
            f.flush()
    with (output / "summary.tsv").open("w", newline="") as f:
        rows = csv.writer(f, delimiter="\t")
        rows.writerow(("direction", "law", "packet_samples", "stock_Msamples_s", "vive_Msamples_s",
                       "paired_vive_over_stock_ns", "paired_p25", "paired_p75"))
        for case, values in measurements.items():
            rates = [statistics.median(frames * args.cycles * 1000 / v[name] for v in values)
                     for name in ("stock", "vive")]
            ratios = [v["vive"] / v["stock"] for v in values]
            q1, median, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
            rows.writerow((*case, *(round(x, 3) for x in [*rates, median, q1, q3])))
    print((output / "summary.tsv").read_text(), end="")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--builds", type=Path, default=CACHE / "vive-substitution")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--packet-sizes", nargs="+", type=int, default=[160, 4096])
    p.add_argument("--blocks", type=int, default=16)
    p.add_argument("--cycles", type=int, default=16)
    p.add_argument("--prepare-only", action="store_true", help="check outputs and build the harnesses")
    benchmark(p.parse_args())
