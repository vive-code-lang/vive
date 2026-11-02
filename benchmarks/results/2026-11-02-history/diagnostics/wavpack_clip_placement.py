#!/usr/bin/env python3
"""Compare WavPack clipping implementations on the same input and output addresses."""
import argparse
import json
from pathlib import Path
from statistics import median
import sys
from tempfile import TemporaryDirectory
from zlib import crc32

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY.parents[2]))

from benchmarks.build import command
from benchmarks.experiments import compile_variant
from benchmarks.measure import host

KERNEL = "audio_wv_clip"
VARIANTS = {"counted": "counted-signed", "noalias": "noalias-signed", "admitted": "admitted-signed"}


def compile_driver(build, product, directory):
    """Keep the stock workload's C++ compiler, flags, headers and link libraries."""
    stock_driver = Path(product["driver"])
    commands = json.loads((stock_driver.parent / "commands.json").read_text())
    args = next(row.copy() for row in commands if row[-1] == str(stock_driver))
    stock_main = Path(build["prepared"]) / "driver" / "driver.cpp"
    args[args.index(str(stock_main))] = str(Path(__file__).with_suffix(".cpp"))
    args.remove(str(Path(product["inputs"]) / "workload.cpp"))
    driver = directory / "placement-driver"
    args[-1] = str(driver)
    command(args)
    return driver


def summarize(samples):
    times = {}
    for line in samples.splitlines():
        src, dst, _, arm, elapsed, calls, _ = line.split("\t")
        arms = times.setdefault((int(src), int(dst)), {})
        arms.setdefault(arm, []).append(int(elapsed) / int(calls))
    placements = []
    for (src, dst), arms in times.items():
        ratios = [counted / rust for counted, rust in zip(arms["counted"], arms["rust"])]
        placements.append({"input_mod64": src, "output_mod64": dst,
                           "median_ns_per_call": {arm: median(values) for arm, values in arms.items()},
                           "paired_counted_over_rust": median(ratios)})
    return placements


def replay(build, directory, cpu, quick):
    machine = host(cpu)
    product = build["products"][KERNEL]
    arms = product["arms"]
    inputs = Path(product["inputs"])
    directory.mkdir(parents=True, exist_ok=True)
    driver = compile_driver(build, product, directory)
    libraries = {label: (compile_variant(STUDY, build, KERNEL, patch, "after.c", directory),
                         arms["after"]["symbol"]) for label, patch in VARIANTS.items()}
    for label in ("rust", "cpp"):
        libraries[label] = (arms[label]["library"], arms[label]["symbol"])
    calls, blocks = (1025, 1) if quick else (32768, 10)
    args = [driver, str(calls), str(blocks)]
    for label, (library, symbol) in libraries.items():
        args.extend((label, library, symbol))
    samples = command(args, cwd=inputs)
    (directory / "placement.tsv").write_text(samples)
    placements = summarize(samples)
    ratios = [row["paired_counted_over_rust"] for row in placements]
    result = {"suite_revision": build["manifest"]["suite_revision"], "host": machine,
              "quick": quick, "calls_per_sample": calls, "blocks": blocks,
              "stock_output_crc32": f"{crc32((inputs / 's32le.bin').read_bytes()):08x}",
              "placements": placements, "median_counted_over_rust": median(ratios),
              "range_counted_over_rust": [min(ratios), max(ratios)]}
    (directory / "placement.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, required=True, help="stock benchmark build directory")
    parser.add_argument("--out", type=Path, help="retain samples, summary and native variants")
    parser.add_argument("--cpu", type=int, help="pin the replay to a Linux CPU")
    parser.add_argument("--quick", action="store_true", help="verify all placements with one short block")
    args = parser.parse_args()
    build = json.loads((args.built.resolve() / "build.json").read_text())
    with TemporaryDirectory(prefix="vive-wavpack-placement-") as scratch:
        result = replay(build, args.out.resolve() if args.out else Path(scratch), args.cpu, args.quick)
    print(f"Checked {len(result['placements'])} placements against stock PCM {result['stock_output_crc32']}")
    if not args.quick:
        low, high = result["range_counted_over_rust"]
        print(f"Median paired counted C/Rust {result['median_counted_over_rust']:.3f}x "
              f"(placement range {low:.3f}–{high:.3f}x)")


if __name__ == "__main__":
    main()
