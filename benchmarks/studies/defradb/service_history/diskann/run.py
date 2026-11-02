#!/usr/bin/env python3
"""Grade and time real DiskANN top-ten queries on the persisted Rust fixtures."""
import argparse
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
DIMENSIONS = (16, 32, 64)
MODES = ("cache", "store")
MASK = (1 << 64) - 1
COHORTS = {"table": ("stock", "manual-rust", "manual-cpp", "before", "after"),
           "distance": ("stock", "before-distance", "after-distance")}


def ranks(data):
    return [(int(row[0]), [(int(hit.split(":")[0]), int(hit.split(":")[1], 16)) for hit in row[1:]])
            for line in data.splitlines() if (row := line.split())]


def grade(executable, path, mode, expected):
    observed = ranks(subprocess.check_output([executable, "grade", path, mode], text=True))
    if observed != expected:
        for got, want in zip(observed, expected):
            if got != want:
                raise ValueError(f"{executable.name} {path.name} {mode} query {want[0]}: {got[1]} != {want[1]}")
        raise ValueError(f"{executable.name} {path.name} {mode} returned {len(observed)} query rows")


def timed(executable, path, mode, repeats, expected):
    line = subprocess.check_output([executable, "bench", path, mode, str(repeats)], text=True)
    ns, count, ids, bits = map(int, line.split())
    expected_ids = sum(key for _, row in expected for key, _ in row)
    expected_bits = sum(value for _, row in expected for _, value in row)
    if (count, ids, bits) != (repeats * len(expected), repeats * expected_ids & MASK, repeats * expected_bits & MASK):
        raise ValueError(f"timed ranks differ for {executable}, {path.name}, {mode}: {line.strip()}")
    return ns, count


def run(args, work):
    with tarfile.open(HERE / "fixtures.tar.gz") as archive:
        archive.extractall(work, filter="data")
    roles = args.arm or COHORTS[args.family]
    products = {role: args.products.resolve() / role / "search" for role in roles}
    modes = args.mode or MODES
    qualified = args.dimension or (DIMENSIONS if args.family == "table" else (16,))
    measured = args.dimension or (qualified if args.original else (16,))
    original_blocks = 31 if args.family == "table" else 25
    rounds = args.rounds if args.rounds is not None else (original_blocks if args.original else 3)
    repeats = args.repeats if args.repeats is not None else (9 if args.original else 1)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    oracles, hits = {}, 0
    for dimension in qualified:
        for mode in modes:
            key = dimension, mode
            oracles[key] = ranks((work / f"{dimension}-{mode}.tsv").read_text())
            hits += sum(len(row) for _, row in oracles[key])
            for executable in products.values():
                grade(executable, work / f"{dimension}.bin", mode, oracles[key])
    rows = []
    rng = random.Random(args.seed)
    if not args.check_only:
        for block in range(rounds):
            shapes = [(dimension, mode) for dimension in measured for mode in modes]
            rng.shuffle(shapes)
            for dimension, mode in shapes:
                order = list(products)
                rng.shuffle(order)
                for role in order:
                    ns, count = timed(products[role], work / f"{dimension}.bin", mode, repeats,
                                      oracles[dimension, mode])
                    rows.append(dict(block=block, dimension=dimension, mode=mode, arm=role,
                                     queries=count, elapsed_ns=ns))
    summary = {}
    for dimension, mode in {(row["dimension"], row["mode"]) for row in rows}:
        times = {role: {row["block"]: row["elapsed_ns"] / row["queries"] for row in rows
                        if (row["dimension"], row["mode"], row["arm"]) == (dimension, mode, role)}
                 for role in roles}
        summary[f"{dimension}-{mode}"] = {
            "median_ns_per_query": {role: statistics.median(v.values()) for role, v in times.items()},
            "paired_ratio_to_first_arm": {role: statistics.median(v[i] / times[roles[0]][i] for i in v)
                                          for role, v in times.items()},
        }
    return {"boundary": "upstream DiskAnn::search through ranked top ten, after restore and warmup",
            "fixture_nodes": 1224, "codebooks": 8, "qualified_dimensions": qualified,
            "modes": modes, "ranked_hits_checked_per_arm": hits, "cpu": cpu, "seed": args.seed,
            "products": {key: str(value) for key, value in products.items()},
            "measured_queries": sum(r["queries"] for r in rows), "rows": rows, "summary": summary}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=COHORTS, nargs="?", default="table")
    p.add_argument("--products", type=Path, default=Path(os.environ.get(
        "VIVE_DISKANN_PRODUCTS", ".research-cache/benchmarks/defradb-services/diskann/products")))
    p.add_argument("--arm", action="append", help="prepared product subdirectory; repeat to select a cohort")
    p.add_argument("--dimension", type=int, choices=DIMENSIONS, action="append")
    p.add_argument("--mode", choices=MODES, action="append")
    p.add_argument("--rounds", type=int)
    p.add_argument("--repeats", type=int, help="complete passes over twenty original queries per sample")
    p.add_argument("--seed", type=int, default=49175)
    p.add_argument("--cpu", type=int)
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--original", action="store_true", help="original 31-block table or 25-block indexed-distance clocks")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if (args.rounds is not None and args.rounds < 1) or (args.repeats is not None and args.repeats < 1):
        p.error("rounds and repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-diskann-") as temp:
        report = json.dumps(run(args, Path(temp)), indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
