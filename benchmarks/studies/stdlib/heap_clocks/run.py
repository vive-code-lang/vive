"""Clock the original BinaryHeap storage, key-shape and drain lifecycles on Linux."""
import argparse
from collections import defaultdict
import gzip
import importlib.util
import json
import os
from pathlib import Path
from statistics import median, quantiles
import tempfile

from model import MASK, digest
import prepare


def load_operator(path):
    spec = importlib.util.spec_from_file_location("heap_clock_operator", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def history(panel):
    with gzip.open(prepare.HERE / "history" / (panel + ".json.gz"), "rt") as source:
        return json.load(source)


def regrade(record):
    children = {s["pid"]: s for s in record["samples"]}
    if len(children) != len(record["samples"]):
        raise ValueError("a child identity occurs twice in this clock tape")
    for row in children.values():
        kind, n, mode, layout = row["case"]
        checksum, elapsed = map(int, row["stdout"].split())
        if row["status"] or checksum != digest(kind, n, mode) * row["repeats"] & MASK or elapsed != row["elapsed_ns"]:
            raise ValueError(("child output", row["pid"], kind, n, mode, layout))
    cells = defaultdict(list)
    for group in record["groups"]:
        ordered = [children[p] for p in group["pids"]]
        if ([r["arm"] for r in ordered] != group["order"] or
                any(r["phase"] != "full" or r["case"] != group["case"] or r["block"] != group["block"] for r in ordered)):
            raise ValueError(("group children", group["pids"]))
        eligible = all(r["sibling_ticks"] == 0 and r["cpu_wall"] >= .98 for r in ordered)
        if eligible != group["accepted"]:
            raise ValueError(("group admission", group["pids"]))
        if eligible:
            cells[tuple(group["case"])].append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in ordered})
    summaries = []
    arms = list(record["protocol"]["modes"])
    for case, admitted in sorted(cells.items()):
        if len(admitted) != len(record["protocol"]["orders"]):
            raise ValueError(("missing admitted orders", case))
        pairs = {}
        for i, left in enumerate(arms):
            for right in arms[i + 1:]:
                ratios = [r[left] / r[right] for r in admitted]
                q1, middle, q3 = quantiles(ratios, n=4, method="inclusive")
                pairs[left + "/" + right] = {"p25": q1, "median": middle, "p75": q3}
        summaries.append({"case": case, "groups": len(admitted),
                          "median_ns": {a: median(r[a] for r in admitted) for a in arms}, "paired": pairs})
    return {"cells": summaries, "children": len(children), "offered": len(record["groups"]),
            "admitted": sum(g["accepted"] for g in record["groups"])}


QUICK = {
    "storage-rust": [("heap_word", 4096, 2, "clock-first"), ("heap_owner", 4096, 1, "kernel-first")],
    "storage-three-arm": [("heap_word", 4096, 0, "clock-first"), ("heap_owner", 4096, 4, "kernel-first")],
    "increasing-path": [("heap_word_ascending", 65536, 2, "clock-first"),
                        ("heap_owner_ascending", 65536, 0, "kernel-first")],
    "diverse-path": [("heap_word_mixed", 65536, 0, "clock-first"),
                     ("heap_owner_repeated", 65536, 2, "kernel-first")],
    "resident-compiler": [("heap_word_ascending", 65536, 2, "clock-first"),
                          ("heap_owner_mixed", 65536, 2, "kernel-first")],
    "drain": [("drain_word", 4096, 6, "clock-first"), ("drain_owner", 4096, 7, "kernel-first")],
}


def sources_for(cohort, panel):
    if cohort == "original":
        return {role: (role if role in ("cpp", "rust", "base", "opt") else "historical", "path" if role == "path" else "stock")
                for role in prepare.PANELS[panel]["historical_arms"]}
    variant = "path" if cohort == "frozen-path" else "stock"
    return {role: (role, variant if role in ("before", "after") else "stock")
            for role in ("before", "after", "cpp", "rust")}


def ownership(exe, kind, n, mode, role):
    result = prepare.execute([exe, n, mode, 1], capture_output=True, text=True)
    checksum = int(result.stdout.split()[0])
    allocations = list(map(int, result.stderr.split()))
    is_drain = kind.startswith("drain_")
    created = n + (n // 2 if is_drain and mode == 7 else n if not is_drain and mode == 3 else 0)
    owners = created if "_owner" in kind else 0
    grows = not is_drain and mode in (4, 5)
    backings = 2 if grows and role == "cpp" else 1
    resizes = int(grows and role != "cpp")
    if (checksum != digest(kind, n, mode) or sum(allocations[:3]) != allocations[3] or
            allocations[3:] != [owners + backings, resizes, owners]):
        raise ValueError(("allocation or result witness", kind, n, mode, role, checksum, allocations))
    return {"digest": checksum, "created_payloads": owners, "allocations": allocations}


def clock(args, protocol, cohort, cases, root):
    dest = root / cohort
    dest.mkdir()
    bindings = sources_for(cohort, args.panel)
    qualified, roles = [], {}
    for kind, n, mode, layout in cases:
        words = kind.split("_")
        prefix = "_".join(words[:2])
        shape = words[2] if len(words) > 2 else "ascending"
        for name, (role, variant) in bindings.items():
            product = prepare.build(args, args.panel, shape, variant, role)
            exe = product / (prefix + "-" + layout)
            alias = dest / (kind + "-" + name + "-" + layout)
            if not alias.exists():
                alias.symlink_to(exe)
            roles[kind + "/" + name] = json.loads((product / "build.json").read_text())
            if args.prepare_only:
                continue
            qualified.append({"case": [kind, n, mode, layout], "arm": name,
                              **ownership(product / (prefix + "-audit"), kind, n, mode, name)})
    if args.prepare_only:
        return {"products": roles}
    # The original receivers use a 45 ms pilot, the recorded target and their own order schedule.
    if args.original:
        source, _ = prepare.sources(args, args.panel, "ascending", "stock")
        operator = load_operator(source / "core/bench/btree-into/sample_clear.py")
        options = {}
        target = protocol["target_ms"]
    else:
        operator = load_operator(args.repo / "core/bench/btree-into/sample_clear.py")
        names = tuple(bindings)
        orders = [names[i:] + names[:i] for i in range(len(names))]
        options = {"orders": orders, "pilot_ms": 10, "max_attempts": max(64, len(cases) * len(orders) * 8)}
        target = args.target_ms
    operator.measure(dest, args.cpu, cases, digest, target, modes=dict.fromkeys(bindings, 0),
                     seed=args.seed if args.seed is not None else protocol["seed"], name="heap", **options)
    protocol = json.loads((dest / "heap-protocol.json").read_text())
    samples = [json.loads(l) for l in (dest / "heap-samples.jsonl").read_text().splitlines()]
    groups = [json.loads(l) for l in (dest / "heap-groups.jsonl").read_text().splitlines()]
    for sample in samples:
        sample["argv"][0] = Path(sample["argv"][0]).name
    observed = {"protocol": protocol, "samples": samples, "groups": groups}
    return {"products": roles, "qualified": qualified, "observed": observed, "summary": regrade(observed)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("panel", choices=prepare.PANELS)
    parser.add_argument("--history", action="store_true", help="regrade every retained original child and group")
    parser.add_argument("--original", action="store_true", help="run the exact original geometry, role set and duration")
    parser.add_argument("--full", action="store_true", help="use every original geometry for bounded paired clocks")
    parser.add_argument("--prepare-only", action="store_true", help="build the selected programs without clocking them")
    parser.add_argument("--cpu", type=int, default=None, help="Linux logical CPU with an available SMT sibling")
    parser.add_argument("--seed", type=int)
    parser.add_argument("--target-ms", type=int, default=32, help="bounded per-child target duration")
    parser.add_argument("--out", type=Path)
    prepare.arguments(parser)
    args = parser.parse_args()
    meta = prepare.PANELS[args.panel]
    result = {"panel": args.panel, "historical_source": meta["original"], "public_workload": meta["public_source"]}
    tape = history(args.panel)
    if args.history:
        result["original_observations"] = regrade(tape)
    else:
        args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
        args.issuer_cache = (args.issuer_cache or args.cache).resolve()
        args.cache.mkdir(parents=True, exist_ok=True)
        args.cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
        cases = [tuple(case) for case in tape["protocol"]["cases"]] if args.original or args.full else QUICK[args.panel]
        cohorts = ["original"]
        if not args.original:
            cohorts.append("frozen-stock")
            if args.panel.endswith("-path"):
                cohorts.append("frozen-path")
        with tempfile.TemporaryDirectory(prefix="vive-heap-clock-") as tmp:
            result["cohorts"] = {c: clock(args, tape["protocol"], c, cases, Path(tmp)) for c in cohorts}
    data = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
