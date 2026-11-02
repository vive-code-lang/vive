"""Count the instructions spent on a complete history of a user-defined hash map or set."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import gzip
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.hash_policies.products import EARLIER, ISSUERS, MODES, PHASES, build_lock, compiler, prepare, stage_program, version

MASK = 2**64 - 1
ORIGINAL = json.loads((HERE / "original.json").read_text())


def digest(mode, n, seed):
    value = 7
    if mode.endswith("_map"):
        for i in range(n):
            value = (33 * value + i + 200) & MASK
    for i in range(n):
        resident = i + 100 if mode.endswith("_map") else 31 * i + 7
        value = ((33 * value + resident) * 33 + resident) & MASK
    salt = seed
    for byte in (23).to_bytes(8, "little"):
        salt ^= byte
        salt = (((salt << 9 | salt >> 55) & MASK) * 0x100000001B3) & MASK
    return (33 * value + (31 if mode.startswith("constant") else salt)) & MASK


def selection(phase, full):
    rows = ORIGINAL[phase if phase != "unification" else "clang"]["rows"]
    if full:
        return rows
    if phase == "capacity":
        return [row for row in rows if row["case"] == "rotate_map"]
    return [row for row in rows if (row["case"], row["n"], row["reserve"]) in
            {("constant_set", 256, 0), ("rotate_map", 4096, 0 if phase == "initial" else 1)}]


def functional(products):
    tape = list(itertools.product((0, 1, 6, 7, 16, 37, 129), (17, 23, MASK), (0, 1, 7, 64), (0, 1)))
    wire = "".join(" ".join(map(str, row)) + "\n" for row in tape)
    for (mode, arm), program in products.items():
        received = subprocess.check_output([program], input=wire, text=True)
        expected = "".join(str(digest(mode, n, seed)) + "\n" for n, seed, _, _ in tape)
        if received != expected:
            raise ValueError(f"{mode} {arm} returned an incorrect digest in the functional grid")
    return len(tape) * len(products)


def observe(args, phase, row, arm, program):
    mode = row["case"]
    n, seed, cap, reserve = (row[k] for k in ("n", "seed", "capacity", "reserve"))
    expected = digest(mode, n, seed)
    if expected != row["digest"]:
        raise ValueError(f"{mode}: published digest {row['digest']} differs from oracle {expected}")
    raw = args.work / phase / f"{mode}-{n}-{reserve}-{arm}.callgrind"
    raw.parent.mkdir(parents=True, exist_ok=True)
    command = [program]
    if not args.check_only:
        command = [args.valgrind, "--tool=callgrind", "--instr-atstart=no", "--callgrind-out-file=" + str(raw), program]
    answer = subprocess.run(command, input=f"{n} {seed} {cap} {reserve}\n", text=True,
                            capture_output=True, check=True)
    if answer.stdout != str(expected) + "\n":
        raise ValueError(f"{phase} {arm} {mode} returned {answer.stdout!r}, expected {expected}")
    data = {"phase": phase, "case": mode, "n": n, "seed": seed, "capacity": cap,
            "reserve": reserve, "arm": arm, "digest": expected}
    if not args.check_only:
        data["Ir"] = int(re.search(r"^totals:\s+(\d+)", raw.read_text(), re.M)[1])
        if phase != "unification":
            data["original_Ir"] = row["instructions"][arm]
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=(*PHASES, "all"))
    parser.add_argument("--full", action="store_true", help="measure every retained row in the selected phase")
    parser.add_argument("--chain-order", action="store_true", help="compare preserved and reversed dense chains on the unified issuer")
    parser.add_argument("--functional", action="store_true", help="also run 672 original map/set inputs per arm")
    parser.add_argument("--check-only", action="store_true", help="check digests without Valgrind")
    parser.add_argument("--history", action="store_true", help="read the original marked counts without compiling")
    parser.add_argument("--stage-only", action="store_true", help="restore exact sources without a compiler")
    parser.add_argument("--repo", type=Path, default=ROOT, help="Git repository with the published historical pins")
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-hash-policy-history")
    parser.add_argument("--work", type=Path, help="fresh output directory for raw profiles and report.json")
    parser.add_argument("--cc", default=os.environ.get("CC") or shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=os.environ.get("CXX") or shutil.which("clang++-18") or "clang++")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC") or "rustc")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=4, help="concurrent independent Callgrind processes")
    for role, revision in ISSUERS.items():
        parser.add_argument("--" + role + "-core", type=Path, help="existing core/ build at " + revision[:9])
    args = parser.parse_args()
    phases = list(PHASES) if args.phase == "all" else [args.phase]
    if args.history:
        saved = {phase: ORIGINAL[phase] for phase in phases if phase in ORIGINAL}
        if "dense" in phases:
            saved["dense_elapsed"] = ORIGINAL["dense_elapsed"]
        if "unification" in phases:
            with gzip.open(HERE / "qualification.json.gz", "rt") as handle:
                qualification = json.load(handle)
            name = "chain_order" if args.chain_order else "unification"
            saved[name] = qualification[name]
        print(json.dumps(saved, indent=2))
        return
    args.cache = args.cache.resolve()
    if args.stage_only:
        with build_lock(args.cache):
            if args.chain_order:
                stage_program(args.repo, args.cache, "unification", unified=True)
                compiler(args, "after", build=False)
            else:
                for phase in phases:
                    prepare(args, phase, ())
        print(f"Staged {' '.join(phases)} from {args.repo} in {args.cache}")
        return
    args.work = (args.work or Path(tempfile.mkdtemp(prefix="vive-hash-policy-"))).resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    if args.chain_order:
        from benchmarks.studies.stdlib.hash_policies.chain_order import diagnose
        diagnose(args)
        return
    start = time.monotonic()
    results = []
    grade = {}
    for phase in phases:
        rows = selection(phase, args.full)
        modes = MODES if args.functional else sorted({row["case"] for row in rows})
        with build_lock(args.cache):
            products = prepare(args, phase, modes)
        if args.functional:
            grade[phase] = functional(products)
        jobs = [(args, phase, row, arm, products[row["case"], arm]) for row in rows for arm in PHASES[phase][1]]
        with ThreadPoolExecutor(args.jobs) as pool:
            results.extend(pool.map(lambda job: observe(*job), jobs))
    report = {"metric": "marked guest instructions for one whole map/set history",
              "phase_sources": {p: PHASES[p][0] for p in phases}, "issuer_revisions": ISSUERS,
              "functional_outputs": grade, "elapsed_seconds": time.monotonic() - start, "rows": results}
    if "dense" in phases:
        report["earlier_dense_control"] = EARLIER
    if not args.check_only:
        report["valgrind"] = version(args.valgrind)
    (args.work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(results)} graded histories, {sum(grade.values())} functional outputs in {report['elapsed_seconds']:.2f} s")
    print(args.work / "report.json")


if __name__ == "__main__":
    main()
