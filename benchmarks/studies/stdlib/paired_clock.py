"""Schedule and grade original two-placement collection operation clocks."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import platform
import random
from statistics import median, quantiles
import sys
import time

from benchmarks.studies.stdlib.child_clock import observe

ROOT = Path(__file__).resolve().parents[3]


def validate(family, original):
    labels = original["config"]["labels"]
    groups = defaultdict(dict)
    children = original["children"]
    for child in children:
        case, _, _, _, calls, _, _, _, _, digest = child
        if digest != original["digests"][str(case[2])] * calls & ((1 << 64) - 1):
            raise ValueError(f"changed original child digest in {family}, {case}")
    for case, block, order, accepted, indexes in original["pairs"]:
        times = {}
        for role, index in zip(order, indexes):
            observed, arm, phase, number, calls, elapsed, cpu, wall, parked, digest = children[index]
            expected = original["digests"][str(case[2])] * calls & ((1 << 64) - 1)
            if (observed, arm, phase, number, digest) != (case, role, "full", block, expected):
                raise ValueError(f"changed paired subject in {family}, {case}, block {block}")
            times[role] = elapsed / calls
        if accepted:
            groups[tuple(case)][block] = times
    for row in original["table"]:
        case = (row["other"], int(row["n"]), labels.index(row["operation"]), row["layout"])
        values = list(groups[case].values())
        candidate = [v["vive"] for v in values]
        other = [v["other"] for v in values]
        ratios = [x / y for x, y in zip(candidate, other)]
        observed = (len(values), round(median(candidate)), round(median(other)), *quantiles(ratios, n=4, method="inclusive"))
        expected = (int(row["pairs"]), int(row["vive_ns"]), int(row["other_ns"]),
                    float(row["q25"]), float(row["paired_median"]), float(row["q75"]))
        if observed != expected:
            raise ValueError(f"the original {family} table disagrees with its child records for {case}")
    return original, {"cells": len(groups), "child_processes": len(children),
                      "attempted_pairs": len(original["pairs"]),
                      "accepted_pairs": sum(len(blocks) for blocks in groups.values())}


def plan(args, original, modes):
    selected = set(modes)
    if args.original_order:
        selected_pairs = [p for p in original["pairs"] if p[3] and p[0][2] in selected]
        return [(p[0], p[1], p[2], max(1, original["children"][p[4][0]][4] // args.batch_divisor))
                for p in selected_pairs]
    config = original["config"]
    rng = random.Random(args.seed)
    jobs = []
    original_batches = {(r["other"], r["operation"], r["layout"]): int(r["calls_per_child"])
                        for r in original["table"]}
    for mode in modes:
        for layout in config["layouts"]:
            for other in config["baselines"]:
                side = rng.randrange(2)
                for block in range(args.blocks):
                    order = ("vive", "other") if (block + side) % 2 else ("other", "vive")
                    calls = args.calls
                    if args.archived_batches:
                        calls = max(1, original_batches[other, config["labels"][mode], layout] // args.batch_divisor)
                    jobs.append(((other, config["case_sizes"][mode], mode, layout), block, order, calls))
    rng.shuffle(jobs)
    return jobs


def execute(args, original, modes, resolve, *, jobs=None, process=False):
    config = original["config"]
    historical = args.comparison == "historical"
    candidate = "candidate" if historical else "after"
    previous = "previous" if historical else "before"
    groups, summary = [], defaultdict(list)
    if jobs is None:
        jobs = plan(args, original, modes)
    for case, block, order, calls in jobs:
        other, _, index, layout = case
        baseline = previous if other == "previous" else other
        while True:
            cells = {}
            for side in order:
                role = candidate if side == "vive" else baseline
                result = observe(args, resolve(args, role, layout), config["case_args"][index],
                                 calls, original["digests"][str(index)], process=process)
                cells[role] = result
            accepted = all(r["cpu_wall"] >= args.min_cpu_wall and
                           (args.sibling is None or not r["sibling_ticks"]) for r in cells.values())
            groups.append({"input": config["labels"][index], "layout": layout, "other": baseline,
                           "block": block, "order": list(cells), "accepted": accepted, "subjects": cells})
            if accepted:
                break
            if sum(g["block"] == block and g["input"] == config["labels"][index] and
                   g["other"] == baseline and g["layout"] == layout for g in groups) >= 24:
                raise RuntimeError(f"CPU or sibling admission repeatedly failed for {case}")
            time.sleep(0.25)
        summary[(config["labels"][index], layout, baseline)].append(
            cells[candidate]["region_ns"] / cells[baseline]["region_ns"])
    return groups, [{"input": name, "layout": layout, "other": other, "pairs": len(values),
                     "candidate_over_other_median": median(values)}
                    for (name, layout, other), values in sorted(summary.items())]


def run(families, representatives, grade, resolve, cache_env, cache_name, frozen_view=None,
        comparisons=("historical", "unification")):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=families)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(cache_env, ROOT / ".research-cache" / cache_name)))
    parser.add_argument("--archived-products", type=Path, help="original ELF tree with FAMILY/ROLE/LAYOUT entries")
    parser.add_argument("--comparison", choices=comparisons, default="historical")
    parser.add_argument("--input", action="append", help="original input label")
    parser.add_argument("--all", action="store_true", help="run every original input")
    parser.add_argument("--original-order", action="store_true", help="use the archived eight-block orders and batch counts")
    parser.add_argument("--archived-batches", action="store_true", help="use the original calls per child with a new balanced schedule")
    parser.add_argument("--batch-divisor", type=int, default=1, help="divide the archived calls per child")
    parser.add_argument("--blocks", type=int, default=4)
    parser.add_argument("--calls", type=int, default=1)
    parser.add_argument("--seed", type=int, default=902941)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--min-cpu-wall", type=float, default=0)
    parser.add_argument("--regrade-only", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.archived_products and args.comparison != "historical":
        parser.error("the archived products contain the original compiler treatments")
    if min(args.blocks, args.calls, args.batch_divisor) <= 0:
        parser.error("blocks, calls and batch divisor must be positive")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    original, archived = grade(args.family)
    if args.comparison == "unification" and frozen_view:
        original = frozen_view(original)
    names = original["config"]["labels"]
    if args.input and any(name not in names for name in args.input):
        parser.error("choose an original input from " + ", ".join(names))
    selected = args.input or (names if args.all else [representatives[args.family]])
    model = next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                  if line.startswith("model name")), platform.machine()) if sys.platform.startswith("linux") else platform.machine()
    out = {"family": args.family, "comparison": args.comparison, "archived": archived,
           "host": {"cpu_model": model, "affinity": sorted(os.sched_getaffinity(0)) if sys.platform.startswith("linux") else None, "sibling": args.sibling},
           "source": original["source"], "previous_source": original["previous"], "original_issuer": original["issuer"],
           "compilers": {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed", "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"} if args.comparison == "unification" else {"historical": original["issuer"]},
           "seed": None if args.original_order else args.seed, "original_order": args.original_order,
           "batch_divisor": args.batch_divisor, "minimum_child_cpu_wall": args.min_cpu_wall,
           "region": original["config"]["region"]}
    if "roles" in original:
        out["original_roles"] = original["roles"]
    if not args.regrade_only:
        out["groups"], out["paired"] = execute(args, original, [names.index(name) for name in selected], resolve)
        out["qualified"] = True
    encoded = json.dumps(out, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(encoded)
    summary = {key: value for key, value in out.items() if key != "groups"}
    print(json.dumps(summary, indent=2))


