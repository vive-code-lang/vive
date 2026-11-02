#!/usr/bin/env python3
"""Measure fitted PQ table preparation or indexed scoring on the captured DiskANN data."""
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
HISTORY = json.loads((HERE / "kernel_history.json").read_text())
CHECKED = ("before-clang", "after-clang", "before-gcc", "after-gcc")
TABLE_LIBRARIES = (*CHECKED, "manual-cpp", "manual-rust")
TABLE = ("stock", "rust", "cpp", *TABLE_LIBRARIES)
DISTANCE = {"stock": "stock", "rust-rows": "rust-rows", "cpp": "cpp", "cpp-rows": "cpp-rows",
            "before-clang": "old", "after-clang": "vive", "before-gcc": "direct_old", "after-gcc": "direct_new"}
MASK = (1 << 64) - 1


def table_command(products, store, role, operation, repeats):
    library = role if role in TABLE_LIBRARIES else "after-clang"
    return [products / "table", store, products / (library + ".so"), products / "cpp-table.so",
            operation, str(repeats)]


def output(command):
    return subprocess.check_output(command, text=True).strip()


def run(args, work):
    products = args.products.resolve()
    original = HISTORY[args.family]
    is_table = args.family == "table"
    dimensions = args.dimension or ([16, 32, 64] if is_table and args.original else [16])
    if not is_table and dimensions != [16]:
        raise ValueError("the original indexed-distance corpus is the 16-dimensional store")
    roles = args.arm or list(TABLE if is_table else DISTANCE)
    invalid = set(roles) - set(TABLE if is_table else DISTANCE)
    if invalid:
        raise ValueError(f"unknown {args.family} arms: {sorted(invalid)}")
    rounds = args.rounds or (original["blocks"] if args.original else 3)
    repeats = args.repeats or (original["passes_per_sample"] if args.original else 1)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tarfile.open(HERE / "fixtures.tar.gz") as archive:
        for dimension in dimensions:
            archive.extract(f"{dimension}.bin", work, filter="data")

    grades, ieee = {}, {}
    for dimension in dimensions:
        store = work / f"{dimension}.bin"
        if is_table:
            libraries = [role for role in roles if role in TABLE_LIBRARIES] or ["after-clang"]
            grades[dimension] = {lib: output(table_command(products, store, lib, "grade", 1))
                                 for lib in libraries}
            if args.extremes and not ieee:
                for lib in libraries:
                    report = output(table_command(products, store, lib, "special", 1))
                    ieee[lib] = [dict(zip(("width", "words", "numeric_differences", "nan_payload_differences", "refused_tables"),
                                          map(int, line.split()))) for line in report.splitlines()]
        else:
            grades[dimension] = output([products / "distance", store, "grade"])
            if args.extremes:
                ieee["distance"] = output([products / "distance", store, "ieee-grade"])

    rows = []
    rng = random.Random(args.seed)
    if not args.check_only:
        for block in range(rounds):
            shapes = dimensions.copy()
            rng.shuffle(shapes)
            for dimension in shapes:
                order = list(roles)
                rng.shuffle(order)
                store = work / f"{dimension}.bin"
                oracle = original["passes"][str(dimension)]
                for role in order:
                    if is_table:
                        operation = "vive" if role in TABLE_LIBRARIES else role
                        command = table_command(products, store, role, operation, repeats)
                    else:
                        command = [products / "distance", store, DISTANCE[role], str(repeats)]
                    ns, count, digest = map(int, output(command).split())
                    expected = (oracle["operations"] * repeats, int(oracle["digest"]) * repeats & MASK)
                    if (count, digest) != expected:
                        raise ValueError(f"{role} {dimension}D measured {(count, digest)}, expected {expected}")
                    rows.append({"block": block, "dimension": dimension, "arm": role, "elapsed_ns": ns,
                                 "operations": count, "digest": str(digest)})
    summary = {}
    for dimension in dimensions if rows else []:
        times = {role: {row["block"]: row["elapsed_ns"] / row["operations"] for row in rows
                        if (row["dimension"], row["arm"]) == (dimension, role)} for role in roles}
        first = times[roles[0]]
        summary[dimension] = {
            "median_ns_per_operation": {role: statistics.median(samples.values()) for role, samples in times.items()},
            "paired_ratio_to_first_arm": {role: statistics.median(v / first[k] for k, v in samples.items())
                                          for role, samples in times.items()},
        }
    return {"family": args.family, "boundary": original["boundary"], "cpu": cpu, "seed": args.seed,
            "issuer_setup": json.loads((products / "setup.json").read_text()), "grades": grades,
            "ieee_extremes": ieee, "rows": rows, "summary": summary}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("table", "distance"))
    p.add_argument("--products", type=Path, default=Path(os.environ.get(
        "VIVE_DISKANN_COMPONENTS", ".research-cache/benchmarks/defradb-services/diskann/components")))
    p.add_argument("--arm", action="append", help="repeat to run selected arms")
    p.add_argument("--dimension", type=int, choices=(16, 32, 64), action="append")
    p.add_argument("--rounds", type=int)
    p.add_argument("--repeats", type=int)
    p.add_argument("--seed", type=int, default=902941)
    p.add_argument("--cpu", type=int)
    p.add_argument("--original", action="store_true")
    p.add_argument("--extremes", action="store_true", help="run the captured IEEE controls and report payload differences")
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if (args.rounds is not None and args.rounds < 1) or (args.repeats is not None and args.repeats < 1):
        p.error("rounds and repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-pq-kernels-") as temp:
        report = json.dumps(run(args, Path(temp)), indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
