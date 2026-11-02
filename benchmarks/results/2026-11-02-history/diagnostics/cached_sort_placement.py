#!/usr/bin/env python3
"""Replay paired cached-word radix sorts on Linux with shared physical pages."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
from tempfile import TemporaryDirectory


def experiment(build, scratch, smoke):
    manifest = json.loads((build / "build.json").read_text())
    source = Path(__file__).with_suffix(".c")
    arms = manifest["products"]["std_slice_cached_words"]["arms"]
    programs = {}
    for arm in ("before", "after"):
        program = programs[arm] = scratch / arm
        obj = build / "native/std_slice_cached_words" / Path(arms[arm]["object"]).name
        wrap = [f"-Wl,--wrap={name}" for name in ("malloc", "calloc", "realloc", "free")]
        subprocess.run(["clang", "-O3", "-march=native", "-pthread", "-fno-pie", "-no-pie",
                        *wrap, source, obj, "-o", program], check=True)
    samples, calls = (2, 8) if smoke else (5, 221)
    files = []
    for i in range(2 if smoke else 20):
        path = scratch / f"pages-{i}"
        with path.open("wb") as backing:
            backing.truncate(3 << 20)
        files.append(path)

    addresses = set()
    def probe(index, arm, spacing):
        raw = subprocess.check_output([programs[arm], files[index], str(spacing), str(samples),
                                       str(calls)], text=True).split()
        addresses.add(tuple(raw[:3]))
        return [float(value) for value in raw[3:]]

    rng = random.Random(65537)
    paired = {i: {arm: [] for arm in programs} for i in range(len(files))}
    jobs = [(i, arm) for i in paired for arm in programs] * (1 if smoke else 3)
    rng.shuffle(jobs)
    for i, arm in jobs:
        paired[i][arm].append(probe(i, arm, 0))
    times = {i: {arm: median(map(median, runs)) for arm, runs in values.items()}
             for i, values in paired.items()}
    fast = min(times, key=lambda i: times[i]["after"])
    slow = max(times, key=lambda i: times[i]["after"])
    offsets = (0, 128) if smoke else range(0, 4096, 128)
    sweep = {i: {arm: defaultdict(list) for arm in programs} for i in {fast, slow}}
    jobs = [(i, arm, offset) for i in sweep for arm in programs for offset in offsets] * (1 if smoke else 2)
    rng.shuffle(jobs)
    for i, arm, offset in jobs:
        sweep[i][arm][offset].append(probe(i, arm, offset))
    if len(addresses) != 1:
        raise RuntimeError(f"kernel, heap or stack addresses changed between arms: {addresses}")
    ratios = [v["after"] / v["before"] for v in times.values()]
    return {"suite_revision": manifest["manifest"]["suite_revision"], "smoke": smoke,
            "cpu_affinity": sorted(os.sched_getaffinity(0)), "seed": 65537, "calls": calls,
            "samples_per_process": samples, "addresses_hex": next(iter(addresses)),
            "median_post_pre": median(ratios), "range_post_pre": [min(ratios), max(ratios)],
            "fast_backing": fast, "slow_backing": slow, "paired_samples_ns": paired,
            "padding_samples_ns": sweep}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="stock build directory")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true", help="verify setup and digests with a short sample")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-cached-placement-") as scratch:
        result = experiment(args.build.resolve(), Path(scratch), args.smoke)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Median matched post/pre {result['median_post_pre']:.3f}x over {len(result['paired_samples_ns'])} backings")


if __name__ == "__main__":
    main()
