"""Replay the resident predicate clock or the same-code address experiment."""
import argparse
from collections import defaultdict
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
import json
import math
import os
from pathlib import Path
import random
from statistics import median, quantiles
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import KINDS, LAYOUTS, PLACEMENT, options, prepare, stage
from benchmarks.studies.stdlib.child_clock import MASK, observe

LABELS = {"predicate": "split", "placement": "query-placement"}
DEFAULT = {"predicate": [("split_word", 4096, 2, "clock-first"), ("split_word", 4096, 4, "kernel-first"),
                         ("split_owner", 4096, 3, "clock-first"), ("split_owner", 4096, 5, "kernel-first")],
           "placement": [("unique", 4096, 2, "clock-first"), ("repeated", 4096, 2, "clock-first")]}


def source_module(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@cache
def placement_digest(kind, n, mode):
    if kind == "unique":
        return (7 * 33 * 33 if n == 0 else (7 * 33 * 33 + n - 1) * 33 + n) & MASK
    h, start = 7, 0
    for pos in range(0, n, 4):
        h = (33 * h + pos - start) & MASK
        start = pos + 1
    return (33 * ((33 * h + n - start) & MASK) + n) & MASK


def arms(family, kind, layout, products):
    if family == "predicate":
        return [(r, products / f"{kind}-{r}-{layout}") for r in ("vive", "rust")]
    return [(f"address-{r['residue']}", products / f"{kind}-{r['residue']}-{layout}")
            for r in PLACEMENT["bindings"] if r["pattern"] == kind and r["layout"] == layout]


def check(family, products, cases, gold):
    checked, allocation_rows = 0, []
    for kind, n, mode, layout in cases:
        for _, exe in arms(family, kind, layout, products):
            for size in (0, 1, 4, 17, n):
                witness, _ = map(int, subprocess.check_output([exe, str(size), str(mode), "3"]).split())
                if witness != gold(kind, size, mode) * 3 & MASK:
                    raise ValueError((exe, size, mode, witness))
                checked += 1
    if family == "predicate":
        for kind, n, mode in sorted({c[:3] for c in cases}):
            for role in ("vive", "rust"):
                result = subprocess.run([products / f"{kind}-{role}-audit", str(n), str(mode), "3"],
                                        text=True, capture_output=True, check=True)
                counts = list(map(int, result.stderr.split()))
                if counts != [0] * 6 or int(result.stdout.split()[0]) != gold(kind, n, mode) * 3 & MASK:
                    raise ValueError((kind, n, mode, role, result.stdout, counts))
                allocation_rows.append({"kind": kind, "n": n, "mode": mode, "role": role, "counts": counts})
    return {"three_call_output_checks": checked, "zero_allocation_rows": allocation_rows}


def instructions(args, cases, products, gold):
    original = {(r["pattern"], r["n"], r["layout"]): r["guest_ir"]
                for r in PLACEMENT["one_query_marked_instructions"]}
    rows = []
    with tempfile.TemporaryDirectory() as temporary:
        directory = args.output.with_suffix(".profiles") if args.output else Path(temporary)
        directory.mkdir(parents=True, exist_ok=True)
        for kind, n, mode, layout in cases:
            for role, exe in arms(args.family, kind, layout, products):
                dump = directory / f"{kind}-{n}-{mode}-{layout}-{role}.cg"
                result = subprocess.run(["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                                         "--toggle-collect=state_query", "--callgrind-out-file=" + str(dump),
                                         exe, str(n), str(mode), "1"], text=True, capture_output=True, check=True,
                                        env=os.environ | {"LD_BIND_NOW": "1"})
                value, _ = map(int, result.stdout.split())
                count = int(next(line.split()[1] for line in dump.read_text().splitlines() if line.startswith("summary:")))
                if value != gold(kind, n, mode) or args.family == "placement" and count != original[kind, n, layout]:
                    raise ValueError((kind, n, mode, layout, role, value, count))
                rows.append({"case": (kind, n, mode, layout), "role": role, "guest_ir": count})
    return rows


def quick(args, cases, products, gold, seed):
    repeats, pilots = {}, []
    for case in cases:
        kind, n, mode, layout = case
        for role, exe in arms(args.family, kind, layout, products):
            sample = observe(args, exe, (n, mode), 1, gold(kind, n, mode))
            more = max(1, math.ceil(500_000 / sample["region_ns"]))
            second = observe(args, exe, (n, mode), more, gold(kind, n, mode))
            repeats[case, role] = max(1, math.ceil(args.target_ms * 1e6 * more / second["region_ns"]))
            pilots.append({"case": case, "role": role, "children": [sample, second]})
    jobs = list(product(cases, range(args.blocks)))
    random.Random(seed).shuffle(jobs)
    groups, timings = [], defaultdict(list)
    for case, block in jobs:
        kind, n, mode, layout = case
        pair = arms(args.family, kind, layout, products)
        children = {}
        for role, exe in reversed(pair) if block % 2 else pair:
            children[role] = observe(args, exe, (n, mode), repeats[case, role], gold(kind, n, mode))
        times = [children[role]["region_ns"] / children[role]["calls"] for role, _ in pair]
        timings[case].append(times)
        groups.append({"case": case, "block": block, "order": list(children), "children": children})
    rows = []
    for case, values in sorted(timings.items()):
        left, right = [role for role, _ in arms(args.family, case[0], case[3], products)]
        ratios = [a / b for a, b in values]
        quartiles = quantiles(ratios, n=4, method="inclusive") if len(ratios) > 1 else ratios * 3
        rows.append({"case": case, "left": left, "right": right, "pairs": len(values),
                     "left_ns": median(v[0] for v in values), "right_ns": median(v[1] for v in values),
                     "q25": quartiles[0], "paired_median": quartiles[1], "q75": quartiles[2]})
    return {"pilots": pilots, "groups": groups, "rows": rows, "admission": "all completed children retained"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=LABELS)
    options(parser)
    parser.add_argument("--all", action="store_true", help="measure every original cell at the bounded duration")
    parser.add_argument("--schedule", choices=("quick", "original"), default="quick")
    parser.add_argument("--target-ms", type=float, default=5, help="bounded target per arm")
    parser.add_argument("--blocks", type=int, default=2, help="bounded blocks with alternating arm order")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int, help="record this sibling's busy ticks around bounded children")
    parser.add_argument("--output", type=Path, help="write fresh children, witnesses and paired summaries here")
    parser.add_argument("--archived-only", action="store_true", help="independently regrade all original processes")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--instructions", action="store_true", help="mark one whole state_query per selected arm")
    args = parser.parse_args()
    if args.family == "placement" and args.edition != "historical":
        parser.error("the original placement study requires the historical 193-byte query")
    if args.target_ms <= 0 or args.blocks < 1:
        parser.error("the bounded duration and number of blocks must be positive")
    source = stage(args)
    query = source / "bench/slice-split/query"
    sys.path.insert(0, str(query))
    meter = source_module("split_predicate_original_measure", query / "measure.py")
    reconstruct = source_module("split_predicate_paired_replay", source / "bench/owned-vector/paired_replay.py").replay
    label = LABELS[args.family]
    original = HERE / "observations"
    protocol = json.loads((original / f"{label}-protocol.json").read_text())
    cases = list(map(tuple, protocol["cases"]))
    gold = (lambda kind, n, mode: meter.expected(n, mode)) if args.family == "predicate" else placement_digest
    archived = reconstruct(original, label, set(cases), protocol["seed"], gold)
    if args.archived_only:
        print(json.dumps({"original_process_reconstruction": archived}, indent=2))
        return
    _, products = prepare(args, args.family)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    selected = cases if args.all or args.schedule == "original" else DEFAULT[args.family]
    report = {"family": args.family, "edition": args.edition, "source_build": json.loads((products / "build.json").read_text()),
              "archived_original": archived, "fresh_checks": check(args.family, products, selected, gold)}
    if args.instructions:
        report["marked_guest_instructions"] = instructions(args, selected, products, gold)
    if not args.check_only and args.schedule == "quick":
        report["bounded"] = quick(args, selected, products, gold, protocol["seed"])
    if not args.check_only and args.schedule == "original":
        if args.cpu is None:
            parser.error("the original admission rule requires an explicit --cpu and its topology")
        with tempfile.TemporaryDirectory() as temporary:
            raw = Path(temporary) if not args.output else args.output.with_suffix(".children")
            raw.mkdir(parents=True, exist_ok=True)
            for kind, _, _, layout in cases:
                for slot, (_, exe) in zip(("vive", "rust"), arms(args.family, kind, layout, products)):
                    link = raw / f"{kind}-{slot}-{layout}"
                    if not link.exists():
                        link.symlink_to(exe.resolve())
            meter.runner.measure(raw, args.cpu, cases, gold, 175, modes=meter.runner.ARMS,
                                 seed=protocol["seed"], name=label, per_arm_time=True)
            meter.runner.write_ratios(raw, label)
            report["fresh_original_schedule"] = reconstruct(raw, label, set(cases), protocol["seed"], gold)
            report["fresh_ratios_tsv"] = (raw / f"{label}-ratios.tsv").read_text()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"family": args.family, "edition": args.edition, "cells": len(selected),
                      "checks": report["fresh_checks"]["three_call_output_checks"],
                      "archived_admitted": archived["admitted"], "fresh_pairs": len(report.get("bounded", {}).get("groups", []))
                      if args.schedule == "quick" else report.get("fresh_original_schedule", {}).get("admitted", 0)}, indent=2))
    for row in report.get("bounded", {}).get("rows", []):
        print(*row["case"], row["left"], row["right"], f"{row['paired_median']:.3f}x")


if __name__ == "__main__":
    main()
