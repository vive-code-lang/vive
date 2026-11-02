"""Replay the word-join clock's paired schedules and regrade its original child records."""
from collections import defaultdict, deque
import gzip
import itertools
import json
import math
import os
from pathlib import Path
import random
from statistics import median, quantiles
import time

from benchmarks.measure import median_interval
from benchmarks.studies.stdlib.child_clock import busy, observe
from model import LAYOUTS, MASK, SHAPES, digest


def sibling_of(cpu):
    text = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
    siblings = set()
    for item in text.strip().split(","):
        ends = list(map(int, item.split("-")))
        siblings.update(range(ends[0], ends[-1] + 1))
    return next(iter(siblings - {cpu}), None)


def pair_summary(pairs):
    ratios = [a / b for a, b in pairs]
    q25, _, q75 = quantiles(ratios, n=4, method="inclusive") if len(ratios) > 1 else [ratios[0]] * 3
    return {"pairs": len(pairs), "candidate_ns": median(a for a, _ in pairs), "baseline_ns": median(b for _, b in pairs),
            "q25": q25, "median": median(ratios), "q75": q75, "interval95": median_interval(ratios)}


def measure(args, built):
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    args.sibling = sibling_of(cpu) if args.sibling is None else args.sibling
    if args.original and args.sibling is None:
        raise ValueError("the original clock requires a parked physical SMT sibling")
    comparison = built.get("comparison", {})
    candidate = comparison.get("candidate", "after" if args.edition == "frozen" else "bulk")
    baselines = comparison.get("baselines", ("before" if args.edition == "frozen" else "previous", "cpp", "rust"))
    target = (args.target_ms if args.target_ms is not None else 175 if args.original else 15) * 1000000
    floor = min(30000000 if args.original else 3000000, target)
    blocks = args.blocks or (8 if args.original else 2)
    threshold = .98 if args.original else .95
    shapes = {label: pair[int(args.original)] for label, pair in SHAPES.items() if not args.case or label in args.case}
    gold = {label: digest(shape) for label, shape in shapes.items()}
    cells = list(itertools.product(baselines, shapes, LAYOUTS))
    products = built["products"]
    observations, groups, batches, samples = [], [], {}, defaultdict(list)
    order = (candidate, "other")
    subjects_path = args.out / "subjects.jsonl"
    groups_path = args.out / "groups.jsonl"
    with subjects_path.open("w") as subjects, groups_path.open("w") as group_file:
        def sample(cell, arm, calls, phase, block=None):
            other, label, layout = cell
            role = candidate if arm == candidate else other
            row = observe(args, products[role][layout]["executable"], shapes[label], calls, gold[label])
            row.update(case=label, layout=layout, baseline=other, role=role, phase=phase, block=block,
                       stdout=f"{row['digest_sum']} {row['region_ns']}\n")
            observations.append(row)
            print(json.dumps(row), file=subjects, flush=True)
            return row

        for cell in cells:
            calls = 64 if args.original else 8
            while True:
                pilot = [sample(cell, arm, calls, "pilot") for arm in order]
                service = min(row["child_cpu_ns"] for row in pilot)
                if service >= floor:
                    break
                calls = min(calls * 16, max(calls * 2, math.ceil(calls * floor / service)))
            batches[cell] = max(1, math.ceil(target * calls / service))

        jobs = [(cell, block, order if block % 2 == 0 else order[::-1]) for cell in cells for block in range(blocks)]
        random.Random(args.seed).shuffle(jobs)
        queue = deque(jobs)
        while queue:
            cell, block, roles = queue.popleft()
            if args.original and args.sibling is not None:
                previous = busy(args.sibling)
                while True:
                    time.sleep(.075)
                    now = busy(args.sibling)
                    if now == previous:
                        break
                    previous = now
            rows = {arm: sample(cell, arm, batches[cell], "sample", block) for arm in roles}
            admitted = all(r["cpu_wall"] >= threshold and r["sibling_ticks"] == 0 for r in rows.values())
            group = {"cell": cell, "block": block, "order": roles, "admitted": admitted}
            groups.append(group)
            print(json.dumps(group), file=group_file, flush=True)
            if admitted:
                samples[cell].append(tuple(rows[arm]["region_ns"] / batches[cell] for arm in order))
            else:
                queue.append((cell, block, roles))
                if len(groups) > 32 * len(jobs):
                    raise RuntimeError(f"too few quiet blocks on CPU {cpu}; see {subjects_path}")
    return {"cpu": cpu, "sibling": args.sibling, "seed": args.seed, "blocks": blocks,
            "pilot_floor_ns": floor, "target_child_cpu_ns": target, "minimum_cpu_wall": threshold,
            "quiet_sibling_interval_ns": 75_000_000 if args.original and args.sibling is not None else 0,
            "shapes": shapes, "subjects": len(observations), "pilots": sum(r["phase"] == "pilot" for r in observations),
            "attempted_pairs": len(groups), "admitted_pairs": sum(g["admitted"] for g in groups),
            "comparisons": [{"baseline": other, "case": case, "layout": layout, "calls": batches[other, case, layout],
                             **pair_summary(samples[other, case, layout])} for other, case, layout in cells]}


def regrade(path):
    with gzip.open(path, "rt") as stream:
        histories = json.load(stream)
    result = {}
    labels = list(SHAPES)
    for name, original in histories.items():
        subjects, groups = original["subjects"], original["groups"]
        pid = {(r["pid"], r["start_utc_ns"]): r for r in subjects}
        samples = defaultdict(list)
        repetitions = defaultdict(set)
        for row in subjects:
            value, elapsed = map(int, row["stdout"].split())
            expected = digest(SHAPES[labels[row["case"][2]]][1])
            if (row["status"] or row["stderr"] or value != (expected * row["repeats"] & MASK)
                    or elapsed != row["elapsed_ns"] or elapsed <= 0 or row["affinity"] != [original["protocol"]["cpu"]]):
                raise ValueError((name, row))
        for group in groups:
            rows = [pid[tuple(key)] for key in group["processes"]]
            if len({r["repeats"] for r in rows}) != 1 or any(r["case"] != group["case"] for r in rows):
                raise ValueError((name, group["case"], "unpaired child operands"))
            repetitions[tuple(group["case"])].add(rows[0]["repeats"])
            admitted = all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in rows)
            if admitted != group["accepted"] or [r["arm"] for r in rows] != group["order"]:
                raise ValueError((name, group))
            if admitted:
                rates = {r["arm"]: r["elapsed_ns"] / r["repeats"] for r in rows}
                samples[tuple(group["case"])].append((rates["bulk"], rates["other"]))
        comparisons = []
        for key, pairs in samples.items():
            other, _, mode, layout = key
            summary = pair_summary(pairs)
            published = original["paired"].get("/".join((other, str(mode), layout)))
            if published:
                checks = (int(published["pairs"]) == len(pairs),
                          repetitions[key] == {int(published["calls_per_child"])},
                          round(summary["candidate_ns"]) == int(published["bulk_ns"]),
                          round(summary["baseline_ns"]) == int(published["other_ns"]),
                          *(math.isclose(float(published[column]), summary[field], rel_tol=1e-12)
                            for column, field in (("q25", "q25"), ("paired_median", "median"), ("q75", "q75"))))
                if not all(checks):
                    raise ValueError((name, key, published, summary))
            comparisons.append({"baseline": other, "case": labels[mode], "layout": layout, **summary})
        facts = {"subjects": len(subjects), "pilots": sum(r["phase"] == "pilot" for r in subjects),
                 "attempts": len(groups), "admitted": sum(g["accepted"] for g in groups), "cells": len(samples)}
        if original["qualification"] and any(facts[k] != original["qualification"][k] for k in facts):
            raise ValueError((name, facts, original["qualification"]))
        result[name] = {"qualification": facts, "complete_cells": sum(len(v) == 8 for v in samples.values()),
                        "comparisons": comparisons, "protocol": original["protocol"]}
    return result
