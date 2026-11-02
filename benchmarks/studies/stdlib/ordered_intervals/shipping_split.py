#!/usr/bin/env python3
"""Compare the selected ordered partition with the shipped library on one issuer."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.ordered_intervals.prepare import AFTER, build, product_dir, read
from benchmarks.studies.stdlib.ordered_intervals.run import frozen
from benchmarks.studies.stdlib.paired_clock import execute


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--after-core", required=True, type=Path)
    parser.add_argument("--repo", default=ROOT, type=Path)
    parser.add_argument("--stdlib", type=Path, help="already staged core/std from the c601 Git revision")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--seed", type=int, default=902941)
    parser.add_argument("--blocks", type=int, default=8)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    family = "partition-selected"
    cache = args.cache.resolve()
    args.cache = cache
    build(args, family, "after")
    selected = product_dir(cache, family, "after")
    args.cache = cache / "shipping-library" / AFTER
    with tempfile.TemporaryDirectory(prefix="shipping-split-") as tmp:
        library = args.stdlib
        if library is None:
            archive = Path(tmp) / "stdlib.tar"
            with archive.open("wb") as stream:
                subprocess.run(["git", "-C", args.repo, "archive", AFTER, "core/std"], stdout=stream, check=True)
            subprocess.run(["tar", "-xf", archive, "-C", tmp], check=True)
            library = Path(tmp) / "core/std"
        build(args, family, "after", library)
    shipping = product_dir(args.cache, family, "after")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    args.comparison = "historical"
    args.original_order = args.archived_batches = False
    args.calls = 8
    args.batch_divisor = 1
    args.min_cpu_wall = 0.85
    spec = frozen(read("originals")[family])
    names = ["map-65536-sorted-1of8", "map-65536-sorted-4of8", "set-16384-mixed-4of8"]
    inputs = [spec["config"]["labels"].index(name) for name in names]
    executables = {"candidate": shipping / "vive", "previous": selected / "vive",
                   "rust": shipping / "rust", "cpp": shipping / "cpp"}
    groups, paired = execute(args, spec, inputs, lambda _, role, layout: executables[role] / layout)
    receipt = {"issuer": AFTER, "candidate_library": AFTER, "previous_library": spec["source"],
               "controls": {"cpp": "Clang++ std::map/std::set node handles", "rust": "Rust BTreeMap/BTreeSet::split_off"},
               "region": spec["config"]["region"], "seed": args.seed, "cpu": args.cpu, "sibling": args.sibling,
               "groups": groups, "paired": paired}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
