"""Time a complete standard-library workload from two Vive compilers and the Rust/C++ controls."""
import argparse
import csv
from datetime import datetime, timezone
from itertools import product
import json
import os
from pathlib import Path
import random
from statistics import median, quantiles
import sys

BENCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BENCH / "algorithms"))
from measure import build, digest, invoke, run, SEED, SIZES
sys.path.insert(0, str(BENCH / "optimizer"))
from bench import balanced_orders


def measure(args):
    workload = args.workload
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    started = datetime.now(timezone.utc).isoformat()
    for name in ("parent", "candidate"):
        location = out / name
        location.mkdir(exist_ok=True)
        environment = build(location, getattr(args, name).resolve().parent)
    methods = {"parent": ("parent", "vive"), "candidate": ("candidate", "vive"),
               "rust": ("candidate", "rust"), "cpp": ("candidate", "cpp")}

    def call(method, n, mode, repeats=1, audit=False):
        loc, app = methods[method]
        return invoke(out / loc, workload, n, mode, app, repeats, audit)

    cases = list(product(SIZES, (0, 1)))
    with (out / "allocations.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("n", "mode", "method", "allocations", "frees", "digest"))
        for name in methods:
            for n, mode in product((0, 1, 2, 3, 5, 17, 33), (0, 1)):
                call(name, n, mode)
            for n, mode in cases:
                _, line = call(name, n, mode, audit=True)
                mallocs, callocs, aligned, frees, _, _ = map(int, line.split())
                assert mallocs + callocs + aligned == frees
                w.writerow((n, mode, name, mallocs + callocs + aligned, frees, digest(workload, n, mode)))

    rng = random.Random(SEED)
    os.sched_setaffinity(0, {args.cpu})
    values = {(n, m, method): [] for n, m in cases for method in methods}
    for n, mode in cases:
        for name in methods:
            call(name, n, mode, 8)
    with (out / "timings.tsv").open("w", buffering=1) as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("trial", "n", "mode", "position", "method", "cpu", "repeats", "elapsed_ns", "digest"))
        for cycle in range(6):
            orders = balanced_orders(list(methods))
            rng.shuffle(orders)
            for turn, order in enumerate(orders):
                for n, mode in rng.sample(cases, len(cases)):
                    for pos, name in enumerate(order):
                        ns, _ = call(name, n, mode, 8)
                        w.writerow((cycle * 4 + turn, n, mode, pos, name, args.cpu, 8, ns, digest(workload, n, mode)))
                        values[n, mode, name].append(ns / 8)
    for n, mode in cases:
        curr = values[n, mode, "candidate"]
        print(n, mode, "candidate ns", round(median(curr)))
        for name in ("parent", "rust", "cpp"):
            ref = values[n, mode, name]
            ratios = [v / r for v, r in zip(curr, ref)]
            print(name, "ns", round(median(ref)), "ratio quartiles",
                  [round(x, 5) for x in quantiles(ratios, method="inclusive")], "faster", sum(r < 1 for r in ratios))
    environment.update(parent=args.parent_revision, candidate=args.candidate_revision, workload=workload, cpu=args.cpu,
                       cpu_model=next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")),
                       started=started, finished=datetime.now(timezone.utc).isoformat(), blocks=24, repeats=8,
                       symbols={name: run("nm", "-S", "--size-sort", str(out / name / f"{workload}.o")).stdout
                                for name in ("parent", "candidate")})
    (out / "environment.json").write_text(json.dumps(environment, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("parent", "candidate"):
        p.add_argument("--" + name, required=True, type=Path, help="nativeC executable")
        p.add_argument("--" + name + "-revision", required=True)
    p.add_argument("--workload", choices=("search", "stable", "heap"), default="search")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--cpu", required=True, type=int)
    measure(p.parse_args())
