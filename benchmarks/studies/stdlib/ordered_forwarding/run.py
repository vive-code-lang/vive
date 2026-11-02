"""Time complete key or value projections on the original prebuilt 240-key ordered map."""
import argparse
from collections import defaultdict, deque
import gzip
import json
import os
from pathlib import Path
import random
from statistics import median, quantiles
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.studies.stdlib.child_clock import busy, child_cpu
from benchmarks.studies.stdlib.ordered_forwarding.prepare import ROOT, build, defaults


def cell(row):
    return row["kind"], row.get("other", row.get("vive_arm")), row["layout"]


def summary(pairs):
    selected, other = zip(*pairs)
    ratios = [x / y for x, y in pairs]
    q25, middle, q75 = quantiles(ratios, n=4, method="inclusive")
    return {"pairs": len(pairs), "selected_ns": round(median(selected)), "other_ns": round(median(other)),
            "q25_ratio": q25, "median_ratio": middle, "q75_ratio": q75}


def regrade(original):
    children, panels = original["children"], defaultdict(dict)
    used = set()
    for idx, block, order, accepted, refs in original["pairs"]:
        times, passed = {}, True
        for arm, ref in zip(order, refs, strict=True):
            row = children[ref]
            case, label, number, calls, frame, elapsed, cpu, wall, fraction, ticks, pid, utc = row
            if ref in used or (case, label, number, frame) != (idx, arm, block, 3888) or min(calls, elapsed, cpu, wall) <= 0:
                raise ValueError(f"invalid original child {pid} at {utc}")
            used.add(ref)
            times[arm] = elapsed / calls
            passed = passed and fraction >= .98 and cpu / elapsed >= .98 and ticks == 0
        if passed != accepted:
            raise ValueError(f"original pair admission changed for {idx}, block {block}")
        if passed:
            if block in panels[idx]:
                raise ValueError(f"repeated accepted original block {block} for {idx}")
            panels[idx][block] = times["selected"], times["other"]
    if used != {i for i, row in enumerate(children) if row[2] is not None}:
        raise ValueError("the original clock schedule omits a measured child")
    for i, row in enumerate(original["table"]):
        result = summary(panels[i].values())
        expected = {"pairs": int(row["pairs"]), "selected_ns": int(row.get("selected_ns", row.get("vive_ns"))),
                    "other_ns": int(row.get("other_ns", row.get("cpp_ns")))}
        expected.update({k: float(row[k]) for k in ("q25_ratio", "median_ratio", "q75_ratio")})
        if result != expected:
            raise ValueError(f"original table disagrees with its raw child pairs at {cell(row)}")
    return {"cells": len(panels), "children": len(children), "attempted_pairs": len(original["pairs"]),
            "accepted_pairs": sum(map(len, panels.values()))}


def roles(family, comparison):
    if family == "cpp":
        return comparison, "cpp"
    selected = "range" if family == "range" else "forwarded"
    previous = "range-prior" if family == "range" else "forward-prior"
    return selected, previous if comparison == "original" else "rust-" + family


def observe(product, role, kind, layout, calls, sibling):
    program = product / role / (kind + "-" + layout)
    before, cpu_start = busy(sibling), child_cpu()
    start = time.monotonic_ns()
    proc = subprocess.Popen([program, product / (kind + ".input"), product / (kind + ".bin"), str(calls)],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    output, errors = proc.communicate()
    wall = time.monotonic_ns() - start
    process_cpu = round((child_cpu() - cpu_start) * 1e9)
    after = busy(sibling)
    if proc.returncode or errors:
        raise RuntimeError(f"{program} failed with exit {proc.returncode}: {errors}")
    count, size, elapsed, region_cpu = map(int, output.split())
    if (count, size) != (calls, 3888) or min(elapsed, region_cpu) <= 0:
        raise ValueError(f"{program} returned {output!r}")
    return {"role": role, "calls": calls, "frame_bytes": size, "region_ns": elapsed, "region_cpu_ns": region_cpu,
            "process_cpu_ns": process_cpu, "process_wall_ns": wall, "cpu_wall": process_cpu / wall,
            "region_cpu_wall": region_cpu / elapsed, "sibling_ticks": after - before if before is not None else 0}


def schedule(args, original, selected):
    if args.original_order:
        return [(i, block, order, max(1, int(original["table"][i]["calls_per_child"]) // args.batch_divisor))
                for i, block, order, accepted, _ in original["pairs"] if accepted and i in selected]
    rng, jobs = random.Random(args.seed), []
    for i in selected:
        side = rng.randrange(2)
        calls = max(1, int(original["table"][i]["calls_per_child"]) // args.batch_divisor) if args.archived_batches else args.calls
        for block in range(args.blocks):
            order = ["selected", "other"] if (block + side) % 2 else ["other", "selected"]
            jobs.append((i, block, order, calls))
    rng.shuffle(jobs)
    return jobs


def run(args):
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        original = json.load(stream)[args.family]
    grade = regrade(original)
    report = {"family": args.family, "original": grade, "original_protocol": original["protocol"]}
    if args.regrade_only:
        return report
    product = build(args.repo.resolve(), args.cache.resolve(), *defaults())
    selected = [i for i, row in enumerate(original["table"]) if args.all or row["kind"] == args.input]
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    report.update(cpu=args.cpu, sibling=args.sibling, seed=args.seed, check_only=args.check_only,
                  original_order=args.original_order, archived_batches=args.archived_batches,
                  batch_divisor=args.batch_divisor, min_cpu_wall=args.min_cpu_wall,
                  min_region_cpu_wall=args.min_region_cpu_wall, products=str(product))
    if args.check_only:
        reports = []
        for i in selected:
            kind, comparison, layout = cell(original["table"][i])
            for role in roles(args.family, comparison):
                reports.append(observe(product, role, kind, layout, 1, args.sibling))
        report["checks"] = reports
        return report
    todo = deque(schedule(args, original, selected))
    samples, panels, failures = [], defaultdict(list), defaultdict(int)
    while todo:
        i, block, order, calls = todo.popleft()
        kind, comparison, layout = cell(original["table"][i])
        names = dict(zip(("selected", "other"), roles(args.family, comparison), strict=True))
        pair = {arm: observe(product, names[arm], kind, layout, calls, args.sibling) for arm in order}
        admitted = all(row["cpu_wall"] >= args.min_cpu_wall and row["region_cpu_wall"] >= args.min_region_cpu_wall
                       and row["sibling_ticks"] == 0 for row in pair.values())
        samples.append({"cell": i, "block": block, "order": order, "accepted": admitted, "children": pair})
        if admitted:
            panels[i].append((pair["selected"]["region_ns"] / calls, pair["other"]["region_ns"] / calls))
        else:
            failures[i, block] += 1
            if failures[i, block] >= 24:
                raise RuntimeError(f"no admitted pair after 24 attempts at {cell(original['table'][i])}, block {block}")
            todo.append((i, block, order, calls))
    report["samples"] = samples
    report["results"] = [dict(kind=cell(original["table"][i])[0], comparison=cell(original["table"][i])[1],
                              layout=cell(original["table"][i])[2], **summary(panels[i])) for i in selected]
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("range", "forward", "cpp"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_ORDERED_FORWARDING_CACHE", ".research-cache/benchmarks/ordered-forwarding")))
    parser.add_argument("--input", choices=("keys", "values"), default="keys")
    parser.add_argument("--all", action="store_true", help="run both original 485-command inputs")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--regrade-only", action="store_true")
    parser.add_argument("--original-order", action="store_true", help="use the original accepted eight-block schedule and batch sizes")
    parser.add_argument("--archived-batches", action="store_true", help="use original batch sizes with the selected fresh seed")
    parser.add_argument("--batch-divisor", type=int, default=1)
    parser.add_argument("--blocks", type=int, default=4)
    parser.add_argument("--calls", type=int, default=64)
    parser.add_argument("--seed", type=int, default=37219)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--min-cpu-wall", type=float, default=0)
    parser.add_argument("--min-region-cpu-wall", type=float, default=0)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if min(args.calls, args.batch_divisor) < 1 or args.blocks < 2:
        parser.error("calls and batch divisor must be positive, with at least two paired blocks")
    result = run(args)
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
        print(args.output)
    else:
        print(rendered, end="")
