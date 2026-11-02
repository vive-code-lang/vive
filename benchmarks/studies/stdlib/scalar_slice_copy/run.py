"""Measure the original disjoint word, f32 and f64 checked range copies."""
import argparse
from collections import defaultdict
import gzip
import json
import os
from pathlib import Path
import platform
from statistics import median, quantiles
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import paired_clock
from benchmarks.studies.stdlib.scalar_slice_copy.products import PINS, build


def parked_sibling(cpu):
    mask = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings").read_text()
    others = int(mask.strip().replace(",", ""), 16) & ~(1 << cpu)
    return (others & -others).bit_length() - 1 if others else None


def clocks(args, original, products, modes):
    config = original["config"]
    candidate = "candidate" if args.comparison == "historical" else "after"
    frozen = args.comparison == "unification"
    if frozen:
        original = original | {"config": config | {"baselines": ["previous", *config["baselines"]]}}
    args.original_order = args.full and not frozen
    args.archived_batches = False
    args.batch_divisor = 1
    args.blocks = 8 if args.full else 1
    args.calls = 1
    jobs = paired_clock.plan(args, original, modes)
    if args.full and frozen:
        # The original C++ comparison supplies a matched batch for the new before/after pair.
        batches = {(r["other"], r["operation"], r["layout"]): int(r["calls_per_child"]) for r in original["table"]}
        jobs = [(case, block, order, batches["cpp" if case[0] == "previous" else case[0], config["labels"][case[2]], case[3]])
                for case, block, order, _ in jobs]
    def executable(_, role, layout):
        return products[role] / layout
    groups, paired = paired_clock.execute(args, original, modes, executable, jobs=jobs, process=True)
    observations = defaultdict(list)
    for group in groups:
        if group["accepted"]:
            observations[group["input"], group["layout"], group["other"]].append(group["subjects"])
    for row in paired:
        other = row["other"]
        pairs = observations[row["input"], row["layout"], other]
        values = {role: [p[role]["region_ns"] / p[role]["calls"] for p in pairs] for role in (candidate, other)}
        ratios = [a / b for a, b in zip(values[candidate], values[other])]
        row.update(candidate_ns_per_call=median(values[candidate]), other_ns_per_call=median(values[other]))
        if len(pairs) > 1:
            row["ratio_q25"], _, row["ratio_q75"] = quantiles(ratios, n=4, method="inclusive")
    return groups, paired


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("comparison", choices=("historical", "unification"))
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/scalar-slice-copy")
    parser.add_argument("--repo", type=Path, default=ROOT)
    for role in PINS:
        parser.add_argument(f"--{role}-core", type=Path, help=f"prepared {role} Core SDK")
    parser.add_argument("--original-products", type=Path, help="original worker's inputs/copy directory")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc")
    parser.add_argument("--full", action="store_true", help="eight admitted blocks at the recorded calls per child")
    parser.add_argument("--input", action="append", help="select an original case such as f32-inside")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--history", action="store_true", help="regrade the retained original child observations")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with gzip.open(HERE / "original-observations.json.gz", "rt") as stream:
        original, historical = paired_clock.validate("scalar-slice-copy", json.load(stream))
    if args.history:
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(json.dumps({"source": original["source"], "issuer": original["issuer"],
                "qualification": original["qualification"], "counts": historical, "paired": original["table"]}, indent=2) + "\n")
        print(json.dumps(historical))
        return
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        parser.error("the original x86-64-v3 clock products require Linux x86-64")
    if args.original_products and args.comparison != "historical":
        parser.error("the original six linked programs supply the historical comparison")
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    if args.original_products:
        stock = args.original_products.resolve()
        products = {"candidate": stock / "vive", "cpp": stock / "cpp", "rust": stock / "rust"}
    elif args.comparison == "historical":
        stock = build(args, "historical")
        products = {"candidate": stock / "vive", "cpp": stock / "cpp", "rust": stock / "rust"}
    else:
        before, after = build(args, "before"), build(args, "after")
        products = {"before": before / "vive", "after": after / "vive", "cpp": after / "cpp", "rust": after / "rust"}
    args.cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    os.sched_setaffinity(0, {args.cpu})
    if args.full and args.sibling is None:
        args.sibling = parked_sibling(args.cpu)
    if args.full and args.sibling is None:
        parser.error("the original eight-block clock requires a parked SMT sibling")
    args.min_cpu_wall = .98 if args.full else 0.
    config = original["config"]
    args.seed = config["seed"]
    names = args.input or config["labels"]
    if any(name not in config["labels"] for name in names):
        parser.error("choose an original input from " + ", ".join(config["labels"]))
    groups, paired = clocks(args, original, products, [config["labels"].index(name) for name in names])
    report = {"comparison": args.comparison, "mode": "full" if args.full else "bounded", "source": original["source"],
              "issuers": {r: PINS[r] for r in (("historical",) if args.comparison == "historical" else ("before", "after"))},
              "product_origin": "original retained executables" if args.original_products else "source reissued",
              "region": config["region"], "cpu": args.cpu, "sibling": args.sibling, "seed": args.seed,
              "minimum_child_cpu_wall": args.min_cpu_wall, "original": historical, "groups": groups, "paired": paired}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(json.dumps({"comparison": args.comparison, "cells": len(paired), "offers": len(groups),
                      "admitted_pairs": sum(g["accepted"] for g in groups), "children": 2 * len(groups)}))


if __name__ == "__main__":
    main()
