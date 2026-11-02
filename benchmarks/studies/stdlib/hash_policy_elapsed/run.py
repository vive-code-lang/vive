"""Time complete user-defined hash histories through the original resident clock."""

from pathlib import Path
import argparse
import gzip
import json
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.hash_policies.products import (
    DENSE, EARLIER, FLAGS, ISSUERS, MODES, build_lock, compiler, stage_program, version,
)
from benchmarks.studies.stdlib.hash_policies.run import ORIGINAL, digest

ROLES = {
    "historical": ("older", "candidate", "std", "boost_flat"),
    "frozen": ("candidate", "before", "after", "rust", "std", "boost_flat"),
}
CORE_ROLES = {"older": "historical", "candidate": "historical", "before": "before", "after": "after"}


def build(args, modes):
    arms = ROLES[args.cohort]
    if args.programs:
        return args.programs.resolve()
    sources = stage_program(args.repo, args.cache, "dense")
    variants = {"candidate": sources, "before": sources}
    if "older" in arms:
        variants["older"] = stage_program(args.repo, args.cache, "dense", revision=EARLIER)
    if "after" in arms:
        variants["after"] = stage_program(args.repo, args.cache, "unification", unified=True)
    cores = {name: compiler(args, name, build=not args.stage_only)
             for name in sorted({CORE_ROLES[a] for a in arms if a in CORE_ROLES})}
    directory = args.cache / "elapsed" / args.cohort
    if args.stage_only:
        return directory
    directory.mkdir(parents=True, exist_ok=True)
    stamp = directory / "build.json"
    options = {"source": DENSE, "earlier_source": EARLIER, "cc": version(args.cc), "cxx": version(args.cxx),
               "issuers": {k: [ISSUERS[k], str(v)] for k, v in cores.items()}, "flags": FLAGS,
               "link_order": "clock then provider"}
    if "rust" in arms:
        options["rust"] = version(args.rustc)
    previous = json.loads(stamp.read_text()) if stamp.exists() else {}
    cached = previous.get("options") == options
    done = set(previous.get("programs", ())) if cached else set()
    if not cached and stamp.exists():
        stamp.unlink()
    for arm in arms:
        links = []
        if arm in ("std", "boost_flat"):
            obj = directory / (arm + ".o")
            if not cached or not obj.exists():
                macro = ["-DVIVE_BENCH_BOOST_FLAT"] if arm == "boost_flat" else []
                subprocess.run([args.cxx, "-std=c++20", *FLAGS, *macro, "-c", sources / "stock.cpp",
                                "-o", obj], check=True)
            links = [obj, "-lstdc++"]
        if arm == "rust":
            lib = directory / "libstock.a"
            if not cached or not lib.exists():
                subprocess.run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                                "-Ctarget-cpu=x86-64-v3", sources / "stock.rs", "-o", lib], check=True)
            links = [lib, "-ldl", "-lpthread", "-lm"]
        for mode in modes:
            program = directory / f"{mode}-{arm}"
            if program.name in done and program.exists():
                continue
            flags = [args.cc, "-std=c11", *FLAGS]
            if arm in CORE_ROLES:
                core = cores[CORE_ROLES[arm]]
                unit = directory / f"{mode}-{arm}.c"
                with unit.open("wb") as output:
                    subprocess.run([core / ".lake/build/bin/nativeC", "export", variants[arm] / "words.vive",
                                    mode, "vive_history"], stdout=output, check=True)
                inputs = [HERE / "clock.c", unit]
                if arm in ("before", "after"):
                    inputs.append(core / "runtime/runtime.c")
                subprocess.run([*flags, "-I", core / "runtime", *inputs, "-o", program], check=True)
            else:
                subprocess.run([*flags, "-DSTOCK_MODE=" + str(MODES.index(mode)), HERE / "clock.c",
                                *links, "-o", program], check=True)
            done.add(program.name)
    stamp.write_text(json.dumps({"options": options, "programs": sorted(done)}, indent=2) + "\n")
    return directory


def summaries(rows, profiles, arms, target, rng):
    results = []
    for profile in profiles:
        selected = [row for row in rows if row["case"] == profile["case"] and row["reserve"] == profile["reserve"]]
        medians = {arm: round(statistics.median(row["elapsed_ns"][arm] / row["repetitions"] for row in selected))
                   for arm in arms}
        ratios = {}
        for arm in arms:
            if arm == target:
                continue
            paired = [row["elapsed_ns"][target] / row["elapsed_ns"][arm] for row in selected]
            bootstrap = sorted(statistics.median(rng.choices(paired, k=len(paired))) for _ in range(8000))
            ratios[arm] = [statistics.median(paired), bootstrap[200], bootstrap[7799]]
        results.append({"case": profile["case"], "reserve": profile["reserve"], "median_ns": medians, "ratios": ratios})
    return results


def measure(args, programs, profiles, blocks, repetitions):
    arms = ROLES[args.cohort]
    count = len(arms)
    # This gives the original [0, 1, 3, 2] row for four arms. Cyclic shifts
    # balance order and predecessor effects for the separate six-arm cohort.
    design = [0] + [(i + 1) // 2 if i % 2 else count - i // 2 for i in range(1, count)]
    rng = random.Random(args.seed)
    rows = []
    for block in range(blocks):
        sequence = list(enumerate(profiles))
        rng.shuffle(sequence)
        for index, profile in sequence:
            order = [arms[(block + index + i) % count] for i in design]
            mode, n, seed, reserve = (profile[k] for k in ("case", "n", "seed", "reserve"))
            expected = digest(mode, n, seed)
            samples = {}
            for arm in order:
                answer = subprocess.check_output([programs / f"{mode}-{arm}", str(n), str(seed), str(reserve),
                                                  str(repetitions)], text=True)
                result, observed_reps, elapsed = map(int, answer.split())
                if (result, observed_reps) != (expected, repetitions):
                    raise ValueError(f"{mode} {arm} returned {answer.strip()!r}")
                samples[arm] = elapsed
            rows.append({"block": block, "case": mode, "reserve": reserve, "repetitions": repetitions,
                         "digest": expected, "order": order, "elapsed_ns": samples})
        (args.work / "partial.json").write_text(json.dumps(rows) + "\n")
    target = "candidate" if args.cohort == "historical" else "after"
    processes = len(rows) * count
    used = {CORE_ROLES[arm] for arm in arms if arm in CORE_ROLES}
    return {"cohort": args.cohort, "library": DENSE, "issuers": {role: ISSUERS[role] for role in sorted(used)},
            "checked_sources": {arm: EARLIER if arm == "older" else DENSE for arm in arms if arm in CORE_ROLES},
            "source": "supplied programs" if args.programs else "public Git source",
            "seed": args.seed, "affinity": sorted(os.sched_getaffinity(0)), "blocks": blocks,
            "processes": processes, "warm_histories": 4 * processes, "timed_histories": repetitions * processes,
            "metric": "CLOCK_MONOTONIC_RAW nanoseconds over complete histories after four successful warm calls",
            "rows": rows, "summary": [] if args.check_only else summaries(rows, profiles, arms, target, rng)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cohort", choices=ROLES)
    parser.add_argument("--full", action="store_true", help="all eight original inputs in 12 balanced blocks")
    parser.add_argument("--blocks", type=int, help="override the original or quick block count")
    parser.add_argument("--repetitions", type=int, default=48)
    parser.add_argument("--seed", type=int, default=50327)
    parser.add_argument("--cpu", type=int, help="eligible Linux CPU for the resident clocks")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-hash-policy-history")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--programs", type=Path, help="directory with the corresponding clock executables")
    parser.add_argument("--cc", default=os.environ.get("CC") or shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=os.environ.get("CXX") or shutil.which("clang++-18") or "clang++")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC") or "rustc")
    parser.add_argument("--lake", default="lake")
    for role in ("historical", "before", "after"):
        parser.add_argument("--" + role + "-core", type=Path)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--history", action="store_true")
    options.add_argument("--stage-only", action="store_true")
    options.add_argument("--build-only", action="store_true")
    options.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    if args.history:
        file = "original.json.gz" if args.cohort == "historical" else "qualification.json.gz"
        with gzip.open(HERE / file, "rt") as source:
            data = json.load(source)
        print(json.dumps(data if args.cohort == "historical" else data["frozen"], indent=2))
        return
    args.cache = args.cache.resolve()
    profiles = ORIGINAL["dense"]["rows"]
    if not args.full:
        profiles = [row for row in profiles if row["case"] in ("rotate_map", "constant_set") and row["reserve"] == 1]
    modes = sorted({row["case"] for row in profiles})
    with build_lock(args.cache):
        programs = build(args, modes)
    if args.stage_only or args.build_only:
        print(programs)
        return
    if not hasattr(os, "sched_getaffinity"):
        parser.error("the original CLOCK_MONOTONIC_RAW qualification runs on Linux")
    cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    os.sched_setaffinity(0, {cpu})
    args.work = (args.work or Path(tempfile.mkdtemp(prefix="vive-hash-elapsed-"))).resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    blocks = args.blocks or (12 if args.full else len(ROLES[args.cohort]))
    result = measure(args, programs, profiles, 1 if args.check_only else blocks,
                     1 if args.check_only else args.repetitions)
    out = args.work / "report.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['processes']} graded clock processes, {result['timed_histories']} timed histories")
    print(out)


if __name__ == "__main__":
    main()
