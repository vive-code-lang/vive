#!/usr/bin/env python3
"""Time the original owning hash lookup, cached entry or set layout programs."""
import argparse
from collections import Counter, defaultdict
import gzip
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import ROOT, build

MASK = (1 << 64) - 1
TREATMENTS = {
    "borrowed": {"vive": "borrowed", "rust": "borrowed", "cpp": "borrowed"},
    "entry": {"vive": "entry", "composed": "composed", "rust": "entry", "cpp": "entry"},
    "growth": {"release": "release", "double": "growth-double", "previous": "stock", "rust": "release"},
    "grouped": {"candidate": "grouped", "corrected-n2": "two-head", "corrected-canonical": "grouped-stock", "rust": "grouped"},
    "shuffled": {"dense": "shuffled-release", "stock": "shuffled-stock", "rust": "shuffled-release", "cpp": "shuffled-release"},
    "read": {"vive": "read-release", "previous": "read-release", "rust": "read-release", "cpp": "read-release"},
}


def cohort(stage, path):
    if stage != "set":
        return stage
    return "read" if "/borrowed-release/" in path else Path(path).name.split("-", 1)[0]


def geometry(group, row):
    kind = row.get("case", "set")
    if kind == "set":
        kind = "mixed" if group == "shuffled" else "ordered"
    return kind, int(row.get("n", row.get("records"))), int(row.get("mode", row.get("reserved")))


def grade(stage, saved, expected):
    result, tables = {}, {}
    for path, data in saved[stage].items():
        rows = data["rows"]
        if "timings.tsv" in path:
            group = cohort(stage, path)
            counts = Counter()
            for row in rows:
                kind, size, mode = geometry(group, row)
                value = expected[kind][str(size)][mode]
                if group == "grouped":
                    value = value * int(row["repeats"]) & MASK
                assert int(row.get("digest", row.get("aggregate_digest"))) == value
                counts[(kind, size, mode, int(row["block"]))] += 1
            assert set(counts.values()) == {len(TREATMENTS[group])}
            tables[group] = rows
        if path.endswith("hashes.tsv"):
            assert all(len({row[x] for x in ("python", "vive", "rust", "cpp")}) == 1 for row in rows)
        if path.endswith("dispatch.jsonl.gz"):
            launches = Counter(row["pid"] for row in rows if row["event"] == "launch")
            exits = Counter(row["pid"] for row in rows if row["event"] == "exit" and row["status"] == 0)
            assert launches == exits
        result[path] = {"revision": data["git"], "rows": len(rows)}
    return result, tables


def program(args, group, role, kind):
    selected = next(iter(TREATMENTS[group].values()))
    if role in ("before", "after"):
        variant, language, edition = selected, "vive", role
    else:
        variant = TREATMENTS[group].get(role, selected)
        language = role if role in ("rust", "cpp") else "vive"
        edition = "original"
    products = build(args, variant, edition)
    if group == "read":
        return products / (kind + "-" + ("previous" if role == "previous" else language))
    executable = kind if group in ("entry", "borrowed") else "set"
    return products / (executable + "-" + language)


def observe(path, size, mode, repeats, value, *, allocation=False):
    executable = path.with_name(path.name + "-audit") if allocation else path
    argv = [str(executable), str(size), str(mode), str(repeats)]
    start = time.monotonic_ns()
    child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    stdout, stderr = child.communicate()
    if child.returncode:
        raise RuntimeError((argv, child.returncode, stderr))
    digest, elapsed = map(int, stdout.split())
    assert digest == value * repeats & MASK, (argv, digest, value)
    row = {"pid": child.pid, "start_ns": start, "wall_ns": time.monotonic_ns() - start,
           "repeats": repeats, "digest": digest, "elapsed_ns": elapsed}
    if allocation:
        malloc, calloc, realloc_null, frees, resizes, size16 = map(int, stderr.split())
        total = malloc + calloc + realloc_null
        assert total == frees, (argv, stderr)
        row["allocations"] = {"malloc": malloc, "calloc": calloc, "realloc_null": realloc_null,
                              "total": total, "frees": frees, "resizes": resizes, "size16": size16}
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", choices=("borrowed", "entry", "set"))
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_LEGACY_HASH_CACHE", ROOT / ".research-cache/legacy-hash")))
    p.add_argument("--issuers", type=Path)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    p.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--history-only", action="store_true")
    p.add_argument("--full", action="store_true", help="reissue every original child in its saved order")
    p.add_argument("--all", action="store_true", help="use all recorded operand geometries")
    p.add_argument("--frozen", action="store_true", help="hold the original source across both checked compilers, Clang++ and Rust")
    p.add_argument("--blocks", type=int, default=2)
    p.add_argument("--seed", type=int, default=20261026)
    p.add_argument("--cpu", type=int)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    args.issuers = (args.issuers or args.cache / "issuers").resolve()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    expected = json.loads((HERE / "inputs.json").read_text())
    saved = json.load(gzip.open(HERE / "original.json.gz", "rt"))
    history, tables = grade(args.stage, saved, expected)
    report = {"stage": args.stage, "history": history, "scope": "saved observations",
              "timed": [], "allocation": [], "median_ns_per_lifecycle": []}
    if not args.history_only:
        rng = random.Random(args.seed)
        summary = defaultdict(list)
        for group, rows in tables.items():
            inputs = sorted({geometry(group, r) for r in rows})
            if not (args.all or args.full):
                inputs = [case for case in inputs if case[1:] == (4096, 0)]
            roles = tuple(("before", "after", "cpp", "rust") if args.frozen else TREATMENTS[group])
            programs = {}
            plan = []
            for kind, size, mode in inputs:
                value = expected[kind][str(size)][mode]
                for role in roles:
                    exe = program(args, group, role, kind)
                    programs[kind, role] = exe
                    observation = observe(exe, size, mode, 1, value, allocation=True)
                    report["allocation"].append(observation | {"group": group, "kind": kind, "size": size, "mode": mode, "role": role})
                if not args.full or args.frozen:
                    order = list(roles)
                    for block in range(args.blocks):
                        if block % 2 == 0:
                            rng.shuffle(order)
                        else:
                            order.reverse()
                        plan.extend((kind, size, mode, block, role, 1) for role in order)
            if args.full and not args.frozen:
                plan = [(*geometry(group, row), int(row["block"]), row["app"], int(row["repeats"])) for row in rows]
            for kind, size, mode, block, role, repeats in plan:
                value = expected[kind][str(size)][mode]
                observation = observe(programs[kind, role], size, mode, repeats, value)
                report["timed"].append(observation | {"group": group, "kind": kind, "size": size, "mode": mode, "role": role, "block": block})
                summary[(group, kind, size, mode, role)].append(observation["elapsed_ns"] / repeats)
        report["scope"] = "compiler comparison" if args.frozen else "original source operations"
        report["median_ns_per_lifecycle"] = [[*key, median(values)] for key, values in summary.items()]
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(json.dumps({"stage": args.stage, "scope": report["scope"], "historical_rows": sum(t["rows"] for t in history.values()),
                      "timed_processes": len(report["timed"]), "allocator_processes": len(report["allocation"]), "qualified": True}))


if __name__ == "__main__":
    main()
