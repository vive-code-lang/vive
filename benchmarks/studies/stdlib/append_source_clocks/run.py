"""Replay the ordered append or scalar self-extension region on its original operands."""
import argparse
from collections import defaultdict
import gzip
import json
import os
from pathlib import Path
from statistics import median, quantiles
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.paired_clock import validate
from benchmarks.studies.stdlib.child_clock import observe
from benchmarks.studies.stdlib.clock_admission import admitted_groups

FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
REPRESENTATIVES = {"ordered": "map-interleaved", "scalar": "middle-spare"}


def historical(family):
    data = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))[family]
    if family == "scalar":
        for row in data["table"]:
            row["vive_ns"] = row["checked_ns"]
    data, grade = validate(family, data)
    grade["pilots"] = sum(child[2] == "pilot" for child in data["children"])
    return data, grade


def jobs(data, modes, comparison, full, divisor):
    records = []
    for case, block, order, admitted, indexes in data["pairs"]:
        other, n, index, layout = case
        if not admitted or index not in modes:
            continue
        calls = max(1, data["children"][indexes[0]][4] // divisor)
        if comparison == "historical" and (full or block < 2):
            records.append((case, block, order, calls))
        if comparison == "unification" and (full or block < 2) and other in ("rust", "cpp", "cpp-matched"):
            records.append((case, block, order, calls))
            if other == "rust":
                records.append((("previous", n, index, layout), block, order[::-1], calls))
    return records


def pair_group(args, data, comparison, resolve, job):
    candidate = "candidate" if comparison == "historical" else "after"
    case, block, order, calls = job
    other, _, index, layout = case
    baseline = "before" if other == "previous" else other
    children = []
    for side in order:
        role = candidate if side == "vive" else baseline
        child = observe(args, resolve(role, layout), data["config"]["case_args"][index],
                        calls, data["digests"][str(index)], process=True)
        child["role"] = role
        children.append(child)
    return {"comparison": comparison, "input": data["config"]["labels"][index], "layout": layout,
            "other": baseline, "block": block, "order": [c["role"] for c in children],
            "children": children}


def medians(groups, candidate):
    cells = defaultdict(list)
    for group in groups:
        if group["accepted"]:
            measurements = {row["role"]: row for row in group["children"]}
            cells[(group["input"], group["layout"], group["other"])].append(
                [measurements[role]["region_ns"] / measurements[role]["calls"]
                 for role in (candidate, group["other"])])
    rows = []
    for (name, layout, other), samples in sorted(cells.items()):
        checked, baseline = zip(*samples)
        q25, center, q75 = quantiles([x / y for x, y in samples], n=4, method="inclusive")
        rows.append({"operation": name, "layout": layout, "other": other, "pairs": len(samples),
                     "candidate_ns": round(median(checked)), "other_ns": round(median(baseline)),
                     "q25": q25, "paired_median": center, "q75": q75})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=REPRESENTATIVES)
    parser.add_argument("--full", action="store_true", help="all original operands, calibrated batches and admitted orders")
    parser.add_argument("--comparison", choices=("historical", "unification", "both"), default="both")
    parser.add_argument("--input", action="append", help="select an original operation")
    parser.add_argument("--held-programs", type=Path, help="original directory containing ROLE/clock-first and ROLE/clock-padded")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--regrade-only", action="store_true")
    mode.add_argument("--set-representation", action="store_true", help="compare the checked set and Rust set with Rust maps carrying unit or word values")
    parser.add_argument("--seed", type=int, default=81263, help="order seed for the supplementary set comparison")
    mode.add_argument("--source-checks", type=Path, metavar="DIR", help="run the original ownership or scalar-bit histories in a new output directory")
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_APPEND_REPO", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_APPEND_CACHE", ROOT / ".research-cache/append-source-clocks")))
    parser.add_argument("--issuers", type=Path, default=os.environ.get("VIVE_APPEND_ISSUERS"), help="JSON mapping compiler revisions to prepared Core directories")
    parser.add_argument("--cpu", type=int, default=os.environ.get("VIVE_APPEND_CPU"))
    parser.add_argument("--sibling", type=int, default=os.environ.get("VIVE_APPEND_SIBLING"))
    parser.add_argument("--min-cpu-wall", type=float)
    parser.add_argument("--batch-divisor", type=int, help="divide original calls per child")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--raw", type=Path, help="stream every offered group and its individual children")
    args = parser.parse_args()
    if args.set_representation and args.family != "ordered":
        parser.error("the set representation control belongs to ordered append")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.held_programs:
        if args.comparison == "unification":
            parser.error("the held programs contain the historical sources")
        args.comparison = "historical"
    args.min_cpu_wall = args.min_cpu_wall if args.min_cpu_wall is not None else (.98 if args.full else .9)
    divisor = args.batch_divisor or (1 if args.full else 16)
    data, grade = historical(args.family)
    names = data["config"]["labels"]
    inputs = args.input or (names if args.full else [REPRESENTATIVES[args.family]])
    modes = [names.index(name) for name in inputs]
    comparisons = ("historical", "unification") if args.comparison == "both" else (args.comparison,)
    result = {"family": args.family, "source": data["source"], "region": data["config"]["region"],
              "original": grade, "full": args.full, "inputs": inputs, "batch_divisor": divisor,
              "minimum_child_cpu_wall": args.min_cpu_wall, "cpu": args.cpu, "sibling": args.sibling,
              "held_programs": str(args.held_programs) if args.held_programs else None, "cohorts": []}
    if args.source_checks:
        from qualification import check_sources
        result["source_checks"] = check_sources(args, data["source"])
    roots = {}
    raw = None
    if args.raw:
        args.raw.parent.mkdir(parents=True, exist_ok=True)
        raw = args.raw.open("w")
    if args.set_representation:
        from set_representation import measure
        result["cohorts"].append(measure(args, data, raw))
        result["inputs"] = sorted({r["input"] for r in result["cohorts"][0]["cells"]})
    for comparison in (() if args.regrade_only or args.source_checks or args.set_representation else comparisons):
        args.comparison = comparison
        schedule = jobs(data, modes, comparison, args.full, divisor)
        candidate = "candidate" if comparison == "historical" else "after"
        def resolve(role, layout):
            revision = FROZEN.get(role, data["issuer"])
            path = args.held_programs
            if path is None:
                from prepare import products
                if revision not in roots:
                    roots[revision] = products(args.family, data["source"], revision, args.repo, args.cache, args.issuers)
                path = roots[revision]
            program = data["config"]["candidate"] if role in ("candidate", "before", "after") else role
            return path / program / layout
        started = time.monotonic()
        groups = admitted_groups(args, schedule, lambda job: pair_group(args, data, comparison, resolve, job), raw)
        result["cohorts"].append({"comparison": comparison, "elapsed_seconds": time.monotonic() - started,
                                  "issuers": FROZEN if comparison == "unification" else {"historical": data["issuer"]},
                                  "accepted": sum(g["accepted"] for g in groups), "offered": len(groups),
                                  "child_processes": sum(len(g["children"]) for g in groups),
                                  "cells": medians(groups, candidate), "groups": groups})
    if raw:
        raw.close()
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({**result, "cohorts": [{k: v for k, v in c.items() if k != "groups"}
                                            for c in result["cohorts"]]}, indent=2))


if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
    main()
