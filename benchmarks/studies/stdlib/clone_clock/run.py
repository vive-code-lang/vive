"""Measure cloning into an already prepared word or owned-box destination."""
from collections import defaultdict
import argparse
import json
import math
import os
from pathlib import Path
import platform
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[3])]
from benchmarks.studies.stdlib.child_clock import busy, observe
from history import cases, digest, grade, history, paired, schedule
from prepare import actors, build, options


def sibling(cpu):
    parts = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip().split(",")
    values = set()
    for part in parts:
        lo, _, hi = part.partition("-")
        values.update(range(int(lo), int(hi or lo) + 1))
    return next(iter(values - {cpu}), None)


def measure(args, config, products, archived_counts):
    cfg = config["config"]
    policy = config["protocol"]
    selected = cfg["candidate"]
    blocks = 8 if args.full else 2
    seed = args.seed if args.seed is not None else cfg["seed"]
    queue = schedule(cfg, blocks, seed)
    subjects, offers = [], []
    pairs = defaultdict(list)
    counts = {}

    def child(case, arm, calls, phase, block):
        other, _, i, layout = case
        role = selected if arm == selected else other
        geometry = cfg["case_args"][i]
        row = observe(args, products[role] / layout, geometry, calls, digest(*geometry))
        row.update(case=case, arm=arm, role=role, phase=phase, block=block, argv=[role + "/" + layout, *geometry, calls])
        subjects.append(row)
        return row

    for case in cases(cfg):
        if not args.full or args.recorded_calls:
            counts[case] = archived_counts[case] if args.full else 1
            continue
        calls = policy["pilot_calls"]
        while True:
            observations = [child(case, arm, calls, "pilot", None) for arm in (selected, "other")]
            fastest = min(r["child_cpu_ns"] for r in observations)
            floor = policy["min_pilot_service_ns"]
            if fastest >= floor:
                break
            calls = min(calls * 16, max(calls * 2, math.ceil(calls * floor / fastest)))
        counts[case] = max(1, math.ceil(policy["target_child_cpu_ns"] * calls / fastest))
    while queue:
        case, block, order = queue.popleft()
        if args.full:
            while True:
                before = busy(args.sibling)
                time.sleep(0.075)
                if before == busy(args.sibling):
                    break
        first = len(subjects)
        rows = [child(case, arm, counts[case], "timed", block) for arm in order]
        accepted = not args.full or all(r["cpu_wall"] >= 0.98 and r["sibling_ticks"] == 0 for r in rows)
        offers.append({"case": case, "block": block, "order": order, "children": [first, first + 1], "accepted": accepted})
        if not accepted:
            queue.append((case, block, order))
            continue
        ns = {row["arm"]: row["region_ns"] / row["calls"] for row in rows}
        pairs[case].append((ns[selected], ns["other"]))
    cells = []
    for case in cases(cfg):
        other, n, i, layout = case
        cells.append({"other": other, "n": n, "operation": cfg["labels"][i], "layout": layout,
                      "calls_per_child": counts[case], **paired(pairs[case])})
    return {"family": args.family, "mode": "full" if args.full else "bounded", "seed": seed,
            "calibration": "historical calls" if args.recorded_calls else ("fresh pilot" if args.full else "one call"),
            "cpu": args.cpu, "sibling": args.sibling, "cells": cells, "offers": offers, "subjects": subjects}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("cursor", "borrowed"))
    options(parser)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--full", action="store_true", help="use the original balanced eight-pair clock and admission")
    parser.add_argument("--recorded-calls", action="store_true", help="use the published per-cell counts in a full replay")
    parser.add_argument("--history", action="store_true", help="regrade all original pilots, offers and paired medians")
    parser.add_argument("--original-products", type=Path, help="original inputs/clone directory containing the linked actors")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    facts, counts = grade(args.family, args.repo)
    if args.history:
        print(json.dumps(facts))
        return
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("the original x86-64-v3 linked clock requires Linux x86-64")
    if args.recorded_calls and not args.full:
        parser.error("--recorded-calls requires --full")
    cfg = history()[args.family]
    if args.original_products:
        products = {r: args.original_products / r for r in (cfg["config"]["candidate"], *cfg["config"]["baselines"])}
    else:
        products = actors(args.family, build(args))
    args.cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    os.sched_setaffinity(0, {args.cpu})
    args.sibling = sibling(args.cpu)
    if args.full and args.sibling is None:
        parser.error("the original full clock observes a parked SMT sibling")
    result = measure(args, cfg, products, counts)
    result["product"] = "original retained executables" if args.original_products else "source reissued"
    result["historical_qualification"] = facts
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"family": args.family, "mode": result["mode"], "cells": len(result["cells"]),
                      "processes": len(result["subjects"]), "offered_pairs": len(result["offers"]),
                      "admitted_pairs": sum(r["accepted"] for r in result["offers"])}))


if __name__ == "__main__":
    main()
