"""Replay the two original compact-finish guard experiments."""
import argparse
import csv
from collections import defaultdict
from importlib import import_module
import itertools
import json
import os
from pathlib import Path
import platform
import random
import runpy
import shutil
import statistics
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive

PIN = "46e7f1c018e7021d0f1e0019b6db8d8b330768a9"
KINDS = ("finish_words", "finish_owners", "dedup_words", "dedup_owners")
SIZES = (4096, 65536)
MASK = (1 << 64) - 1
ARMS = {"screen": ("vive", "immediate", "change", "both"),
        "promotion": ("candidate", "parent", "rust", "cpp")}
CONTRASTS = {"screen": ("immediate/vive", "change/vive", "both/vive", "both/immediate"),
             "promotion": ("candidate/parent", "candidate/rust", "candidate/cpp", "parent/rust")}


def table(path):
    with path.open() as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def quartiles(rows, cohort):
    blocks = defaultdict(lambda: defaultdict(dict))
    for row in rows:
        key = row["case"], int(row["n"]), int(row["mode"])
        blocks[key][int(row["block"])][row.get("arm", row.get("app"))] = int(row["elapsed_ns"])
    result = {}
    for key, runs in blocks.items():
        for name in CONTRASTS[cohort]:
            left, right = name.split("/")
            result[*key, name] = statistics.quantiles(
                [run[left] / run[right] for run in runs.values()], method="inclusive")
    return result


def archived(study, cohort):
    folder = study / ("guards" if cohort == "screen" else "guards/qualified")
    prefix = "" if cohort == "screen" else "qualified-"
    raw = folder / f"{prefix}timings.tsv"
    ratios = folder / f"{prefix}ratios.tsv"
    rows, published = table(raw), table(ratios)
    derived = quartiles(rows, cohort)
    for row in published:
        key = row["case"], int(row["n"]), int(row["mode"]), row["ratio"]
        if [f"{q:.6f}" for q in derived[key]] != [row[name] for name in ("q1", "median", "q3")]:
            raise ValueError(f"original paired quartiles changed at {key}")
    return {"timing_file": str(raw.relative_to(study.parents[2])),
            "ratio_file": str(ratios.relative_to(study.parents[2])), "timed_children": len(rows),
            "ratio_rows": len(published), "recomputed_q1_median_q3": 3 * len(published)}


def build(study, work, cohort, cc, cxx, rust):
    guards = study / "guards/sources"
    x86 = platform.machine().lower() in ("x86_64", "amd64")
    flags = ["-O3", "-march=x86-64-v3"] if x86 else ["-O3", "-mcpu=native"]
    arch = "x86-64-v3" if x86 else "native"
    glibc = platform.libc_ver()[0] == "glibc"

    def compile(*argv):
        subprocess.run(list(map(str, argv)), check=True, stdout=subprocess.DEVNULL)

    if glibc:
        compile(cc, *flags, "-std=c11", "-c", guards / "alloc_audit.c", "-o", work / "audit.o")
    if cohort == "promotion":
        for family, folder in (("finish", study), ("dedup", study.parent / "vector-dedup")):
            compile(cxx, *flags, "-std=c++20", "-c", folder / "controls.cpp", "-o", work / f"{family}-cpp.o")
            compile(rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
                    f"-Ctarget-cpu={arch}", folder / "controls.rs", "-o", work / f"{family}-rust.a")
    clocks = set()
    for kind, arm in itertools.product(KINDS, ARMS[cohort]):
        stem = f"{kind}-{arm}"
        if arm in ("cpp", "rust"):
            family = kind.split("_")[0]
            obj = work / (f"{family}-cpp.o" if arm == "cpp" else f"{family}-rust.a")
            symbol = f"run_{kind}"
        else:
            source = study / "guards/qualified/source" if arm == "candidate" else guards / ("vive" if arm == "parent" else arm)
            obj = work / f"{stem}.o"
            compile(cc, *flags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", guards,
                    "-c", source / f"{kind}.c", "-o", obj)
            symbol = f"vive_{kind}"
        for audit in ([False, True] if glibc else [False]):
            suffix = "-audit" if audit else ""
            clock = work / f"{symbol}{suffix}-clock.o"
            if clock not in clocks:
                clocks.add(clock)
                compile(cc, *flags, "-std=c11", f"-DKERNEL={symbol}", f"-DOWNED_ALLOC_AUDIT={int(audit)}",
                        "-c", guards / "driver.c", "-o", clock)
            compile(cxx if arm == "cpp" else cc, clock, *([work / "audit.o"] if audit else []),
                    obj, "-pthread", "-lm", "-ldl", "-o", work / f"{stem}{suffix}")
    return glibc


def invoke(work, kind, arm, n, mode, reps, digest, audit=False):
    exe = work / f"{kind}-{arm}{'-audit' if audit else ''}"
    child = subprocess.run([exe, str(n), str(mode), str(reps)], check=True, text=True, capture_output=True)
    observed, elapsed = map(int, child.stdout.split())
    if observed != (digest(kind, n, mode) * reps) & MASK:
        raise ValueError((kind, arm, n, mode, reps, observed))
    return elapsed, tuple(map(int, child.stderr.split()))


def check(study, work, cohort, digest, glibc, cc):
    observed = table(study / "carry/allocations.tsv")
    names = ("malloc", "calloc", "initial_realloc", "frees", "resizes", "size16")
    counts = {(r["case"], int(r["n"]), int(r["mode"]), r["app"]): tuple(int(r[k]) for k in names)
              for r in observed}
    lengths = (0, 1, 2, 17, 128, *SIZES) if cohort == "screen" else (0, 1, 2, 9, 16, 32, *SIZES)
    checks = audits = holdout = 0
    for kind, arm, n, mode in itertools.product(KINDS, ARMS[cohort], lengths, range(4)):
        invoke(work, kind, arm, n, mode, 1, digest)
        checks += 1
        if glibc and n in SIZES:
            _, actual = invoke(work, kind, arm, n, mode, 1, digest, audit=True)
            previous = counts[kind, n, mode, arm if arm in ("rust", "cpp") else "vive"]
            if actual != previous:
                raise ValueError((kind, arm, n, mode, actual, previous))
            audits += 1
    if cohort == "promotion":
        qualified = study / "guards/qualified/source"
        original = runpy.run_path(str(qualified / "check.py"))
        cases = list(original["cases"]())
        shutil.copyfile(qualified / "held-out.c", work / "unit.c")
        exe = work / "holdout"
        subprocess.run([cc, "-O2", "-I", study / "guards/sources", "-I", work,
                        study.parent / "deque-gap/audit.c", "-o", exe], check=True)
        raw = "".join(" ".join(map(str, args)) + "\n" for args in cases)
        output = subprocess.check_output([exe], input=raw, text=True).splitlines()
        for args, result in zip(cases, output, strict=True):
            ok, h, calls, *events = result.split()
            trace = [tuple(map(int, item.split(","))) for item in events]
            if (int(ok), int(h), int(calls), trace) != original["expected"](*args):
                raise ValueError((args, result))
        holdout = len(cases)
    return {"ordinary_digests": checks, "original_six_field_allocation_matches": audits,
            "glibc_allocator_observed": glibc, "holdout_allocation_and_refusal_histories": holdout}


def measure(study, work, cohort, digest, seed, all_orders, full):
    rng = random.Random(seed)
    arms = ARMS[cohort]
    cells = list(itertools.product(KINDS, SIZES, range(4)))
    plan = {}
    for cell in cells:
        if all_orders or full:
            orders = list(itertools.permutations(arms))
        else:
            order = list(arms)
            rng.shuffle(order)
            orders = [order[i:] + order[:i] for i in range(len(order))]
        rng.shuffle(orders)
        plan[cell] = orders
    saved = json.loads((study / "guards/qualified/qualified-reps.json").read_text())
    repetitions = {cell: saved["-".join(map(str, cell))] if full and cohort == "promotion" else 4 for cell in cells}
    for kind, n, mode in cells:
        for arm in arms:
            invoke(work, kind, arm, n, mode, 1, digest)
    rows = []
    for block in range(len(plan[cells[0]])):
        rng.shuffle(cells)
        for kind, n, mode in cells:
            cell = kind, n, mode
            for position, arm in enumerate(plan[cell][block]):
                count = repetitions[cell]
                elapsed, _ = invoke(work, kind, arm, n, mode, count, digest)
                rows.append(dict(case=kind, n=n, mode=mode, arm=arm, block=block, position=position,
                                 repeats=count, elapsed_ns=elapsed, digest=digest(kind, n, mode)))
    ratios = [dict(case=k, n=n, mode=m, ratio=name, q1=q[0], median=q[1], q3=q[2])
              for (k, n, m, name), q in sorted(quartiles(rows, cohort).items())]
    return {"cells": len(cells), "blocks": len(plan[cells[0]]), "timed_children": len(rows),
            "original_repetition_counts": cohort == "screen" or full, "rows": rows, "ratios": ratios}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cohort", choices=ARMS)
    parser.add_argument("--archive", action="store_true", help="recompute the saved original ratios only")
    parser.add_argument("--all-orders", action="store_true", help="run all 24 orders at four repeats")
    parser.add_argument("--full", action="store_true", help="run all 24 orders with the original repetition counts")
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--repo", type=Path, default=ROOT, help="Git repository containing the public compact-guard study")
    parser.add_argument("--source-root", type=Path, help="reuse a checkout of the original compact-guard revision")
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-compact-guards-") as temp:
        source = args.source_root or Path(temp)
        if args.source_root is None:
            archive(args.repo, PIN, [
                "core/bench/algorithms/measure.py",
                "core/bench/compact-finish",
                "core/bench/deque-gap/audit.c",
                "core/bench/deque-gap/check.py",
                "core/bench/lifecycles.py",
                "core/bench/owned-vector/owner_trace.h",
                "core/bench/vector-dedup",
            ], source)
        core = source.resolve() / "core"
        study = core / "bench/compact-finish"
        sys.path.insert(0, str(core))
        report = {"cohort": args.cohort, "public_source": PIN, "archive": archived(study, args.cohort)}
        if not args.archive:
            digest = import_module("bench.compact-finish.measure").digest
            work = (args.work or Path(temp)).resolve()
            work.mkdir(parents=True, exist_ok=True)
            glibc = build(study, work, args.cohort, args.cc, args.cxx, args.rustc)
            report["checks"] = check(study, work, args.cohort, digest, glibc, args.cc)
            if args.cpu is not None:
                os.sched_setaffinity(0, {args.cpu})
            report["seed"] = args.seed
            report["cpu"] = args.cpu
            report["compilers"] = {name: subprocess.check_output([compiler, "--version"], text=True).splitlines()[0]
                                   for name, compiler in (("cc", args.cc), ("cxx", args.cxx), ("rust", args.rustc))
                                   if name == "cc" or args.cohort == "promotion"}
            report["measurement"] = measure(study, work, args.cohort, digest, args.seed, args.all_orders, args.full)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
