"""Run the original timed Vec dedup or BTree append operation and its controls."""
import argparse
from collections import defaultdict
from functools import cache
import gzip
import json
import os
from pathlib import Path
import platform
from statistics import median, quantiles
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(HERE), str(ROOT / "core/bench/btree-order")]
from append_perf import digest as tree_digest
from benchmarks.studies.stdlib.child_clock import MASK, busy, child_cpu

ORIGINAL = json.loads(gzip.decompress((HERE / "results/clock-originals.json.gz").read_bytes()))
tree_digest = cache(tree_digest)


def geometry(family, source, case):
    if family == "spines":
        return source["geometry"][str(case[2])]
    return source["geometry"][case[0] if family == "threaded" else case[-2]]


def product_key(family, case, role):
    if family == "first-duplicate":
        kind = case[0].split("_")[0]
        return "/".join((kind, role, case[-1]))
    return "/".join(([case[0]] if family in ("cursor", "rust-slp") else []) + [role, case[-1]])


def expected(family, geom):
    return tree_digest(*geom["args"]) if family in ("spines", "threaded") else geom.get("digest")


def regrade(family, data):
    cells = defaultdict(list)
    for group in data["groups"]:
        case = group["case"]
        arms = {}
        for arm, index in zip(group["order"], group["children"], strict=True):
            row = data["children"][index]
            if (row["case"], row["arm"], row["block"]) != (case, arm, group["block"]):
                raise ValueError((family, case, arm, "original group identity"))
            if "digest" in row:
                gold = expected(family, geometry(family, data, case))
                value = gold * row["calls"] & MASK if family in ("spines", "threaded", "first-duplicate") else gold
                if value != row["digest"]:
                    raise ValueError((family, case, "original complete digest", value, row["digest"]))
            arms[arm] = row
        if group["accepted"]:
            cells[tuple(case)].append(arms)
    if family == "threaded":
        for (label, layout), groups in cells.items():
            old = data["table"][label + "-" + layout]
            for role, values in old["ns"].items():
                samples = [g[role]["region_wall_ns"] / g[role]["calls"] for g in groups]
                q1, med, q3 = quantiles(samples, n=4, method="inclusive")
                if [med, q1, q3] != values:
                    raise ValueError((family, label, role, "original interval quartiles"))
            for role, values in old["paired"].items():
                ratios = [(g["threaded"]["region_wall_ns"] / g["threaded"]["calls"]) /
                          (g[role]["region_wall_ns"] / g[role]["calls"]) for g in groups]
                q1, med, q3 = quantiles(ratios, n=4, method="inclusive")
                if [med, q1, q3] != values:
                    raise ValueError((family, label, role, "original ratio quartiles"))
    else:
        for row in data["table"]:
            if family == "spines":
                case = (row["other"], int(row["n"]), data["config"]["labels"].index(row["operation"]), row["layout"])
            elif family.startswith("unique-"):
                case = (row["name"], row["layout"])
            else:
                case = (row["kind"], row["case"], row["layout"])
            groups = cells[case]
            count = int(row.get("blocks", row.get("pairs")))
            if count != len(groups):
                raise ValueError((family, case, "original admitted groups"))
            for column, raw in row.items():
                if family in ("spines", "first-duplicate") and column in ("vive_ns", "other_ns"):
                    role = column[:-3]
                    value = round(median(g[role]["region_wall_ns"] / g[role]["calls"] for g in groups))
                elif column.endswith("_median_ns"):
                    role = column[:-10]
                    value = round(median(g[role]["region_wall_ns"] / g[role]["calls"] for g in groups), 2)
                elif column.endswith(("_cpu_ns", "_wall_ns")):
                    role, measure, _ = column.rsplit("_", 2)
                    field = "region_" + measure + "_ns"
                    value = round(median(g[role][field] / g[role]["calls"] for g in groups), 2)
                elif "_over_" in column or family in ("spines", "first-duplicate") and column in ("q25", "paired_median", "q75"):
                    if family in ("spines", "first-duplicate"):
                        numerator, denominator, measure, statistic = "vive", "other", "wall", column.replace("paired_", "")
                    else:
                        numerator, rest = column.split("_over_")
                        denominator, statistic = rest.rsplit("_", 1)
                        measure = "wall"
                        if denominator.endswith(("_cpu", "_wall")):
                            denominator, measure = denominator.rsplit("_", 1)
                    field = "region_" + measure + "_ns"
                    ratios = [(g[numerator][field] / g[numerator]["calls"]) / (g[denominator][field] / g[denominator]["calls"])
                              if family in ("spines", "first-duplicate") else g[numerator][field] / g[denominator][field] for g in groups]
                    value = quantiles(ratios, n=4, method="inclusive")[("q25", "median", "q75").index(statistic)]
                else:
                    continue
                if family == "first-duplicate":
                    value = round(value, 5)
                if value != float(raw):
                    raise ValueError((family, case, column, value, raw))
    return {"cells": len(cells), "original_children": len(data["children"]),
            "original_groups": len(data["groups"]), "original_admitted_groups": sum(map(len, cells.values()))}


def check_unique(programs, data, directory):
    count = 0
    for key, exe in programs.items():
        for n in (0, 1, 2, 5, 257, 65536):
            for geom in data["geometry"].values():
                _, shape, method = geom["args"]
                path = directory / "words"
                subprocess.run([exe, str(n), str(shape), str(method), "0", path], check=True, stdout=subprocess.DEVNULL)
                size = n if shape == 0 else (n + 3) // 4
                header = struct.pack("<QQ", size, 2 * max(0, n - 1))
                if path.read_bytes() != header + b"".join(struct.pack("<Q", j) for j in range(size)):
                    raise ValueError((key, n, geom["name"], "complete returned word sequence"))
                count += 1
    return count


def measure(family, geom, exe, calls, sibling):
    args = [*map(str, geom["args"]), str(calls)]
    gold = expected(family, geom)
    if family in ("cursor", "rust-slp"):
        args.append(str(gold))
    previous_ticks, previous_cpu = busy(sibling), child_cpu()
    started = time.monotonic_ns()
    output = subprocess.check_output([exe, *args], text=True)
    wall = time.monotonic_ns() - started
    cpu = round((child_cpu() - previous_cpu) * 1e9)
    end_ticks = busy(sibling)
    row = {"calls": calls, "child_wall_ns": wall, "child_cpu_ns": cpu, "cpu_wall": cpu / wall,
           "sibling_ticks": end_ticks - previous_ticks if sibling is not None else 0}
    words = list(map(int, output.split()))
    if family.startswith("unique-"):
        rounds, row["region_wall_ns"], row["region_cpu_ns"] = words
    elif family in ("cursor", "rust-slp"):
        rounds, value, row["region_wall_ns"], row["region_cpu_ns"] = words
        if value != gold:
            raise ValueError((exe, args, gold, value))
        row["digest"] = value
    else:
        value, row["region_wall_ns"] = words
        rounds = calls
        if value != (gold * calls & MASK):
            raise ValueError((exe, args, gold, value))
        row["digest"] = value
    if rounds != calls or row["region_wall_ns"] <= 0:
        raise ValueError((exe, args, words))
    if "region_cpu_ns" in row:
        row["region_cpu_wall"] = row["region_cpu_ns"] / row["region_wall_ns"]
    return row


def run(args, data):
    family = args.family
    if args.products:
        programs = {k: args.products / rel for k, rel in data["products"].items()}
        if not programs:
            raise ValueError("Use the source-built threaded append workers for this cohort")
    elif family == "first-duplicate":
        from early import clock_programs
        programs = clock_programs(args)
    else:
        from build_clock import build
        programs = build(args, data)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.fresh_root_instructions:
        from fresh_root_ir import measure as measure_instructions
        return measure_instructions(args, programs)
    with tempfile.TemporaryDirectory(prefix="vive-unique-words-") as directory:
        checked = check_unique(programs, data, Path(directory)) if family.startswith("unique-") else 0
    fresh = []
    selected = {"first-duplicate": {"distinct", "runs"}, "cursor": {"distinct-key", "equal-key"}, "spines": {"map-interleaved", "set-equal"},
                "threaded": {"small-map", "4k-interleaved-map"}}.get(family)
    for group in data["groups"]:
        case = group["case"]
        geom = geometry(family, data, case)
        if not group["accepted"] or not args.full and (group["block"] >= args.blocks or selected and geom["name"] not in selected):
            continue
        while True:
            cells = {}
            for index in group["children"]:
                old = data["children"][index]
                role = old["role"]
                calls = old["calls"] if args.full else args.calls
                exe = programs[product_key(family, case, role)]
                cells[role] = measure(family, geom, exe, calls, args.sibling)
            accepted = all(c["cpu_wall"] >= args.min_cpu_wall and c.get("region_cpu_wall", 1) >= args.min_cpu_wall
                           and (args.sibling is None or c["sibling_ticks"] == 0) for c in cells.values())
            fresh.append({"case": case, "block": group["block"], "order": list(cells), "accepted": accepted, "subjects": cells})
            if accepted:
                break
            time.sleep(0.05)
    return {"fresh_groups": fresh, "fresh_admitted": sum(r["accepted"] for r in fresh),
            "fresh_children": sum(len(r["subjects"]) for r in fresh), "complete_word_files": checked,
            "affinity": sorted(os.sched_getaffinity(0)), "sibling": args.sibling, "minimum_cpu_wall": args.min_cpu_wall}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=sorted(ORIGINAL))
    parser.add_argument("--archive", action="store_true", help="regrade every original admitted block from raw children")
    parser.add_argument("--full", action="store_true", help="replay each original admitted order and batch count")
    parser.add_argument("--fresh-root-instructions", action="store_true",
                        help="count the first-duplicate operation on freshly constructed vectors")
    parser.add_argument("--profile-dir", type=Path, help="retain raw fresh-root Callgrind profiles")
    parser.add_argument("--blocks", type=int, default=2)
    parser.add_argument("--calls", type=int, default=2)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int)
    parser.add_argument("--min-cpu-wall", type=float, default=0)
    parser.add_argument("--products", type=Path, help="retained original ELF source-host tree")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_ADJACENT_APPEND_CACHE", ROOT / ".research-cache/adjacent-append")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    source = ORIGINAL[args.family]
    if args.fresh_root_instructions:
        if args.family != "first-duplicate":
            parser.error("--fresh-root-instructions requires the first-duplicate study")
        from fresh_root_ir import original
        history = original()
        grade = {k: history[k] for k in ("operator_source", "original_profile_occurrences",
                                         "distinct_profiles", "original_complete_output_checks")}
    else:
        grade = regrade(args.family, source)
    report = {"family": args.family, "historical": grade, "source": source["source"]}
    if not args.archive:
        model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name"))
        report.update(host={"model": model, "architecture": platform.machine()}, full=args.full,
                      products="retained" if args.products else "source-built", **run(args, source))
    if args.out:
        args.out.write_text(json.dumps(report) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "fresh_groups"}))


if __name__ == "__main__":
    main()
