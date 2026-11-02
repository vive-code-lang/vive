#!/usr/bin/env python3
"""Replay whole deque requests and their marked resident query batches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import lru_cache
import gzip
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import BENCH, CARRY, HERE, HISTORICAL, ISSUERS, ROOT, build, call
sys.path.insert(0, str(ROOT / "core/bench/owned-vector"))
from scoped_ir import read

METHODS = ("binary_search_by", "binary_search_by_key", "partition_point")
ROLES = ("vive", "rust", "cpp")
SCOPES = {"whole": "vive_searching", "search": "deque_queries"}
MASK = (1 << 64) - 1


@lru_cache
def expected(n, rounds, mode):
    scale = 3 if mode == 1 else 2
    digest = 0
    for i in range(rounds):
        needle = (i * 2654435761 + 17) & (2 * n - 1)
        position = min(n, (needle + scale - 1) // scale)
        found = mode != 2 and position < n and scale * position == needle
        digest = (digest * 257 + 2 * position + int(found)) & MASK
    return digest


def table(args, name):
    text = call(["git", "-C", args.repo, "show", CARRY + ":" + BENCH + "/results/" + name])
    return list(csv.DictReader(text.splitlines(), delimiter="\t"))


def regrade(args, history):
    records, controls = [], []
    for treatment in HISTORICAL:
        subject = history[treatment]
        by_key = {}
        for pid, kind, role, n, pivot, rounds, mode, scope, total, digest, edge in subject["profiles"]:
            key = (kind, n, pivot, rounds, METHODS[mode], role, scope)
            if total <= 0 or digest != expected(n, rounds, mode) or key in by_key:
                raise ValueError(("captured profile", treatment, key))
            by_key[key] = total
            records.append(dict(treatment=treatment, kind=kind, n=n, pivot=pivot, rounds=rounds, mode=mode,
                                role=role, scope=scope, pid=pid, ir=total, digest=digest, edge=edge))
        for r in records:
            if r["treatment"] == treatment and r["scope"] == "whole":
                key = (r["kind"], r["n"], r["pivot"], r["rounds"], METHODS[r["mode"]], r["role"], "search")
                if r["edge"] != by_key[key]:
                    raise ValueError(("inclusive query edge", treatment, key))
        for row in subject["paired"]:
            k = (row["kind"], int(row["n"]), int(row["pivot"]), int(row["rounds"]), row["method"])
            for role, scope in itertools.product(ROLES, SCOPES):
                if int(row[role + "_" + scope]) != by_key[k + (role, scope)]:
                    raise ValueError(("paired field", treatment, k, role, scope))
        for kind, role, n, pivot, rounds, mode, digest in subject["controls"]:
            if digest != expected(n, rounds, mode):
                raise ValueError(("captured control", treatment, kind, n, pivot, rounds, mode, role))
            controls.append([treatment, kind, role, n, pivot, rounds, mode, digest])
    if history["physical"]["paired"] != table(args, "by-instructions.tsv"):
        raise ValueError("the 288 published physical whole/search fields differ from their original profile rows")
    if history["comparison"] != table(args, "by-scan-comparison.tsv"):
        raise ValueError("the 192 published logical/physical comparison fields differ from the original table")
    search = {(r["treatment"], r["kind"], r["n"], r["pivot"], r["rounds"], METHODS[r["mode"]], r["role"]):r["ir"]
              for r in records if r["scope"] == "search"}
    for row in history["comparison"]:
        k = (row["kind"], int(row["n"]), int(row["pivot"]), int(row["rounds"]), row["method"])
        for label, treatment, role in (("logical", "logical", "vive"), ("physical", "physical", "vive"),
                                        ("rust", "physical", "rust"), ("cpp", "physical", "cpp")):
            if int(row[label]) != search[(treatment,) + k + (role,)]:
                raise ValueError(("comparison field", label, k))
    return dict(controls=controls, profiles=records, published_fields=480)


def inputs(full):
    if not full:
        return [("owner", n, n // 4, 64, 1) for n in (0, 7, 4096)]
    return [(kind, n, pivot, rounds, mode) for kind in ("word", "owner") for n in (0, 7, 4096, 65536)
            for pivot in sorted({0, n // 4}) for rounds in (64, 4096) for mode in range(3)]


def lane(args, jobs, cpu, directory):
    controls, profiles = [], []
    for treatment, case, role in jobs:
        kind, n, pivot, rounds, mode = case
        exe = directory / treatment / kind / role
        arguments = list(map(str, (n, pivot, rounds, mode)))
        environment = dict(os.environ, LD_BIND_NOW="1")
        normal = int(call(["taskset", "-c", str(cpu), exe, *arguments], env=environment))
        gold = expected(n, rounds, mode)
        if normal != gold:
            raise ValueError(("native output", treatment, case, role, normal, gold))
        controls.append([treatment, kind, role, n, pivot, rounds, mode, normal])
        if n < 4096:
            continue
        counts = {}
        for scope in args.scopes:
            dump = args.profiles / ("-".join(map(str, (treatment, kind, role, n, pivot, rounds, mode, scope))) + ".callgrind")
            argv = ["taskset", "-c", str(cpu), args.valgrind, "--tool=callgrind", "--quiet", "--collect-atstart=no",
                    "--toggle-collect=" + SCOPES[scope], "--callgrind-out-file=" + str(dump), exe, *arguments]
            child = subprocess.run(argv, text=True, capture_output=True, env=environment, check=True)
            dump.with_suffix(".stdout").write_text(child.stdout)
            dump.with_suffix(".stderr").write_text(child.stderr)
            if int(child.stdout) != gold:
                raise ValueError(("marked output", treatment, case, role, scope))
            pid, total, edges = read(dump, ["deque_queries"] if scope == "whole" else [])
            if total <= 0:
                raise ValueError(("unmarked query", treatment, case, role, scope))
            counts[scope] = (total, edges.get("deque_queries"))
            profiles.append(dict(treatment=treatment, kind=kind, n=n, pivot=pivot, rounds=rounds, mode=mode,
                                 role=role, scope=scope, pid=pid, ir=total, digest=gold, edge=edges.get("deque_queries")))
        if len(counts) == 2 and counts["whole"][1] != counts["search"][0]:
            raise ValueError(("whole call includes a different query count", treatment, case, role, counts))
    return controls, profiles


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/deque-projected-search")
    for role in ISSUERS:
        p.add_argument("--" + role + "-core", type=Path)
    p.add_argument("--products", type=Path, help="prepared TREATMENT/KIND/{vive,rust,cpp} programs")
    p.add_argument("--profiles", type=Path)
    p.add_argument("--treatments", nargs="+", choices=[*HISTORICAL, "before", "after"], default=list(HISTORICAL))
    p.add_argument("--roles", nargs="+", choices=ROLES, default=ROLES)
    p.add_argument("--scopes", nargs="+", choices=SCOPES, default=list(SCOPES))
    p.add_argument("--cpus", nargs="+", type=int, help="one physical CPU per independent count lane")
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--valgrind", default="valgrind")
    p.add_argument("--shipping", action="store_true")
    p.add_argument("--full", action="store_true")
    p.add_argument("--prepare", action="store_true")
    p.add_argument("--regrade", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    history = json.loads(gzip.decompress((HERE / "history.json.gz").read_bytes()))
    if args.regrade:
        result = dict(mode="original-regrade", **regrade(args, history))
    else:
        if args.shipping:
            args.treatments = ["before", "after"]
        cpus = args.cpus or [min(os.sched_getaffinity(0))]
        os.sched_setaffinity(0, set(cpus))
        args.cache = args.cache.resolve()
        subjects = {}
        if not args.products:
            if not call([args.rustc, "--version"]).startswith("rustc 1.88.0 "):
                p.error("select Rust 1.88.0 with --rustc")
            subjects = {t:build(args, t, history) for t in args.treatments}
        directory = args.products.resolve() if args.products else args.cache / "products"
        result = dict(mode="prepare" if args.prepare else "full" if args.full else "bounded",
                      subjects=subjects, controls=[], profiles=[])
        if not args.prepare:
            if args.profiles:
                args.profiles.mkdir(parents=True, exist_ok=True)
            else:
                args.cache.mkdir(parents=True, exist_ok=True)
                args.profiles = Path(tempfile.mkdtemp(prefix="marks-", dir=args.cache))
            jobs = list(itertools.product(args.treatments, inputs(args.full), args.roles))
            with ThreadPoolExecutor(max_workers=len(cpus)) as pool:
                arms = [pool.submit(lane, args, jobs[i::len(cpus)], cpu, directory) for i, cpu in enumerate(cpus)]
                for arm in arms:
                    controls, profiles = arm.result()
                    result["controls"].extend(controls)
                    result["profiles"].extend(profiles)
    data = (json.dumps(result, indent=2) + "\n").encode()
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(gzip.compress(data, mtime=0) if args.out.suffix == ".gz" else data)
    print(json.dumps(dict(mode=result["mode"], ordinary=len(result["controls"]), marks=len(result["profiles"]))))


if __name__ == "__main__":
    main()
