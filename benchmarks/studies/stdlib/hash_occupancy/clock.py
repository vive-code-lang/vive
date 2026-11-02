#!/usr/bin/env python3
"""Time one original prepared hash operation against its recorded comparison."""
import argparse
from collections import defaultdict
import csv
from functools import cache
import gzip
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

from prepare import products_for

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.child_clock import busy, child_cpu


@cache
def read(name):
    with gzip.open(HERE / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def key(row):
    comparator = next(row[k] for k in ("comparator", "other", "vive_arm") if k in row)
    return (row["kind"], row["shape"], comparator, row["layout"])


def grade(name):
    data = read("originals")[name]
    cells = defaultdict(list)
    for case, block, order, admitted, indexes in data["pairs"]:
        values = {}
        for arm, index in zip(order, indexes):
            observed, position, _, observed_block, phase, calls, ns, cpu, _, _, _, frame = data["children"][index]
            if (observed, position, observed_block, phase, frame[0]) != (case, arm, block, "full", calls):
                raise ValueError(f"the original child does not belong to {case}, block {block}")
            if not ns or not cpu:
                raise ValueError(f"empty operation clock for {case}, block {block}")
            values[arm] = ns / calls
        if admitted:
            cells[tuple(case)].append(values)
    for row in data["table"]:
        case = key(row)
        samples = cells[case]
        first, second = [name for name in row if name.endswith("_ns")]
        ratios = [x["selected"] / x["other"] for x in samples]
        observed = (len(samples), round(statistics.median(x["selected"] for x in samples)),
                    round(statistics.median(x["other"] for x in samples)),
                    *statistics.quantiles(ratios, n=4, method="inclusive"))
        expected = (int(row["pairs"]), int(row[first]), int(row[second]), float(row["q25_ratio"]),
                    float(row["median_ratio"]), float(row["q75_ratio"]))
        if observed != expected:
            raise ValueError(f"the saved clock disagrees with its child processes for {case}")
    return data, {"cells": len(cells), "child_observations": len(data["children"]),
                  "attempts": len(data["pairs"]), "admitted_pairs": sum(map(len, cells.values()))}


def observe(executable, frame, expected, calls, frame_bytes, sibling):
    first_busy, first_cpu, start = busy(sibling), child_cpu(), time.monotonic_ns()
    proc = subprocess.run([executable, frame, expected, str(calls)], capture_output=True, text=True, check=True)
    wall = time.monotonic_ns() - start
    cpu = round((child_cpu() - first_cpu) * 1e9)
    last_busy = busy(sibling)
    count, returned, region, region_cpu = map(int, proc.stdout.split())
    if proc.stderr or (count, returned) != (calls, frame_bytes) or min(region, region_cpu) <= 0:
        raise ValueError(f"invalid measured result for {executable}: {proc.stdout} {proc.stderr}")
    return {"calls": calls, "returned_bytes": returned, "elapsed_ns": region, "region_cpu_ns": region_cpu,
            "child_cpu_ns": cpu, "child_wall_ns": wall, "sibling_ticks": last_busy - first_busy if sibling is not None else 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=tuple(read("originals")))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HASH_HISTORY_CACHE", ROOT / ".research-cache/hash-occupancy")))
    parser.add_argument("--products", type=Path, help="JSON map of prepared program names to executable paths")
    parser.add_argument("--history-only", action="store_true")
    parser.add_argument("--all", action="store_true", help="run all original source/shape/layout cells")
    parser.add_argument("--shape", help="run one original input, such as fixed65-4096 or sparse257")
    parser.add_argument("--kind", help="select key traversal, value traversal, edit, or one membership treatment")
    parser.add_argument("--layout", choices=("driver-first", "adapter-first"))
    parser.add_argument("--original-order", action="store_true", help="replay the original eight admitted block orders")
    parser.add_argument("--blocks", type=int, default=2)
    parser.add_argument("--batch-divisor", type=int, default=128, help="divide the original calibrated repetitions per child")
    parser.add_argument("--seed", type=int, default=902941)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    data, archived = grade(args.study)
    report = {"study": args.study, "archived": archived}
    rows = data["table"]
    selected_rows = [
        row for row in rows
        if (not args.shape or row["shape"] == args.shape)
        and (not args.kind or row["kind"] == args.kind)
        and (not args.layout or row["layout"] == args.layout)
        and (args.all or args.shape or args.kind or args.layout
             or (row["kind"], row["shape"]) == (rows[0]["kind"], rows[0]["shape"]))
    ]
    if not selected_rows:
        parser.error("the requested input, operation and layout were absent from this study")
    if args.history_only:
        report["paired"] = selected_rows
    if not args.history_only:
        products = products_for(args.cache, args.products, args.study)
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        frames = args.cache / "frames"
        frames.mkdir(parents=True, exist_ok=True)
        for name, body in read("frames").items():
            (frames / name).write_text(body)
        subjects = {(tuple(case), arm): (program, inp, expected, role)
                    for case, arm, program, inp, expected, role in data["subjects"]}
        widths = {(tuple(r[0]), r[1]): r[-1][1] for r in data["children"]}
        cases = {key(r): int(r["calls_per_child"]) for r in selected_rows}
        rng = random.Random(args.seed)
        if args.original_order:
            order = [(tuple(c), b, sides) for c, b, sides, accepted, _ in data["pairs"] if accepted and tuple(c) in cases]
        else:
            order = [(case, block, ("selected", "other") if block % 2 else ("other", "selected"))
                     for case in cases for block in range(args.blocks)]
            rng.shuffle(order)
        groups = []
        ratios = defaultdict(list)
        for case, block, order_arms in order:
            calls = max(1, cases[case] // args.batch_divisor)
            for attempt in range(24):
                results = {}
                for arm in order_arms:
                    program, inp, expected, role = subjects[case, arm]
                    results[arm] = observe(products[program], frames / inp, frames / expected, calls, widths[case, arm], args.sibling)
                    results[arm]["role"] = role
                accepted = all(not v["sibling_ticks"] for v in results.values())
                groups.append({"case": case, "block": block, "order": order_arms, "accepted": accepted, "subjects": results})
                if accepted:
                    ratios[case].append(results["selected"]["elapsed_ns"] / results["other"]["elapsed_ns"])
                    break
            else:
                raise RuntimeError(f"the sibling remained busy for {case}")
        report.update(seed=args.seed, cpu=args.cpu, sibling=args.sibling, batch_divisor=args.batch_divisor,
                      groups=groups, paired=[{"case": case, "pairs": len(v), "selected_over_other": statistics.median(v)}
                                             for case, v in sorted(ratios.items())])
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k,v in report.items() if k != "groups"}, indent=2))


if __name__ == "__main__":
    main()
