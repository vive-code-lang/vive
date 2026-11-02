"""Replay the logical, anchored-run and hoisted-bound sorted deque elapsed clocks."""
import argparse
from collections import Counter, defaultdict
import csv
import gzip
import io
import itertools
import json
import os
from pathlib import Path
import runpy
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import KINDS, LAYOUTS, ROOT, original_sources, prepare

VARIANTS = {"anchored": ("runs", 807151), "hoisted": ("hoisted", 807451)}
BOUNDED = [("search_word", 4096, 5, "clock-first"), ("search_owner", 4096, 7, "kernel-first")]
FULL = list(itertools.product(KINDS, (4096, 65536), range(8), LAYOUTS))


def read_lines(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def helpers(source):
    bench = source / "core/bench"
    reference = runpy.run_path(str(bench / "deque-search/measure.py"), run_name="deque_reference")
    from paired_lifecycle import strategy_ratios
    from sample_clear import measure
    return reference["model"], measure, strategy_ratios


def regrade(policy, directory, model, strategy_ratios):
    original = json.loads(gzip.decompress((HERE / "history.json.gz").read_bytes()))[policy]
    samples = {r["pid"]: r for r in original["samples"]}
    seen = set()
    for r in original["samples"]:
        kind, n, mode, layout = r["case"]
        value, elapsed = map(int, r["stdout"].split())
        if r["status"] or r["stderr"] or elapsed <= 0 or elapsed != r["elapsed_ns"] or value != model(n, mode)[0] * r["repeats"] % 2**64:
            raise ValueError((kind, n, mode, layout, r["pid"], "captured result"))
    accepted = Counter()
    for group in original["groups"]:
        rows = [samples[pid] for pid in group["pids"]]
        quiet = all(r["sibling_ticks"] == 0 and r["cpu_wall"] >= 0.98 for r in rows)
        if (quiet != group["accepted"] or [r["arm"] for r in rows] != group["order"]
                or any(r["case"] != group["case"] or r["block"] != group["block"] for r in rows)):
            raise ValueError((group["case"], group["block"], "captured group"))
        seen.update(group["pids"])
        if quiet:
            accepted[tuple(group["case"])] += 1
    if seen != {pid for pid, r in samples.items() if r["phase"] != "pilot"} or accepted != dict.fromkeys(FULL, 6):
        raise ValueError("Captured deque search schedule is incomplete")
    for field in ("samples", "groups"):
        (directory / ("strategies-" + field + ".jsonl")).write_text(
            "".join(json.dumps(row) + "\n" for row in original[field]))
    strategy_ratios(directory, "logical", VARIANTS[policy][0])
    ratios = (directory / "strategies-ratios.tsv").read_text()
    if ratios != original["ratios"]:
        raise ValueError("Original paired statistics differ")
    return dict(cases=len(accepted), samples=len(samples), pilots=sum(r["phase"] == "pilot" for r in samples.values()),
                attempted_groups=len(original["groups"]), accepted_groups=sum(accepted.values()),
                accepted_children=3 * sum(accepted.values()), ratio_rows=len(list(csv.DictReader(io.StringIO(ratios), delimiter="\t"))))


def checks(products, cases, arms, model):
    frames, allocations, refusals = [], [], []
    for kind, n, mode, layout in cases:
        expected = model(n, mode)[0]
        for arm in arms:
            name = kind + "-" + arm
            stdout = subprocess.check_output([products / (name + "-" + layout), str(n), str(mode), "1"], text=True)
            value, elapsed = map(int, stdout.split())
            if value != expected or elapsed <= 0:
                raise ValueError((kind, n, mode, arm, layout, "complete lifecycle"))
            frames.append([kind, n, mode, layout, arm, value])
    for kind, n, mode in dict.fromkeys(case[:3] for case in cases):
        expected, created = model(n, mode)
        for arm in arms:
            name = kind + "-" + arm
            audit = subprocess.run([products / (name + "-audit"), str(n), str(mode), "1"],
                                   capture_output=True, text=True, check=True)
            counts = list(map(int, audit.stderr.split()))
            owners = created if kind == "search_owner" else 0
            backings = 1 + int(2 <= mode < 6)
            if (int(audit.stdout.split()[0]) != expected or sum(counts[:3]) != counts[3] or counts[5] != owners
                    or (arm != "cpp" and (counts[3] != owners + backings or counts[4]))):
                raise ValueError((kind, n, mode, arm, counts, "allocation ledger"))
            allocations.append([kind, n, mode, arm, counts])
    for kind, arm in itertools.product(KINDS, (a for a in arms if a not in ("rust", "cpp"))):
        lines = subprocess.check_output([products / (kind + "-" + arm + "-refusals")], text=True).splitlines()
        first = lines[0].split()
        if first[0] != "complete" or int(first[1]) != model(17, 5)[0] or not 0 < int(first[2]) == len(lines) - 1:
            raise ValueError((kind, arm, "refusal control"))
        refusals.append(dict(kind=kind, arm=arm, complete=first, denied=[line.split() for line in lines[1:]]))
    return dict(frames=frames, allocations=allocations, refusals=refusals)


def paired(samples, groups, pairs):
    children = {row["pid"]: row for row in samples}
    observations = defaultdict(list)
    for group in groups:
        if group["accepted"]:
            times = {children[p]["arm"]: children[p]["elapsed_ns"] / children[p]["repeats"] for p in group["pids"]}
            for arm, other in pairs:
                observations[(tuple(group["case"]), arm, other)].append((times[arm], times[other]))
    cells = []
    for (case, arm, other), ns in sorted(observations.items()):
        values = [a / b for a, b in ns]
        lo, mid, hi = statistics.quantiles(values, n=4, method="inclusive")
        cells.append(dict(case=case, arm=arm, relative_to=other, groups=len(ns), arm_ns=statistics.median(a for a, _ in ns),
                          other_ns=statistics.median(b for _, b in ns), q25=lo, median=mid, q75=hi))
    return cells


def run(args, directory):
    products = None if args.regrade else prepare(args)
    source = original_sources(args.repo, directory / "source")["logical"] if products is None else products / "inputs/logical"
    model, measure, strategy_ratios = helpers(source)
    grade = regrade(args.policy, directory, model, strategy_ratios)
    result = dict(policy=args.policy, original=grade)
    if args.regrade:
        return result
    result["products"] = str(products)
    if args.prepare:
        return result
    cases = FULL if args.full else BOUNDED
    role, original_seed = VARIANTS[args.policy]
    seed = original_seed if args.seed is None else args.seed
    target = args.target_ms or (175 if args.full else 25)
    cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    result.update(profile="full" if args.full else "bounded", target_ms=target, seed=seed, cpu=cpu, cohorts={})
    for cohort in args.cohorts:
        if cohort == "historical":
            arms = ("logical", role, "rust")
            pairs = ((role, "logical"), (role, "rust"), ("logical", "rust"))
        else:
            arms = ("before", "after", "cpp", "rust")
            pairs = (("after", "before"), ("before", "rust"), ("after", "rust"), ("before", "cpp"), ("after", "cpp"))
        out = directory / cohort
        out.mkdir()
        for kind, arm, layout in itertools.product(KINDS, arms, LAYOUTS):
            name = "-".join((kind, arm, layout))
            (out / name).symlink_to(products / name)
        functional = checks(products, cases, arms, model)
        if args.check:
            result["cohorts"][cohort] = {"functional": functional}
            continue
        measure(out, cpu, cases, lambda kind, n, mode: model(n, mode)[0], target,
                modes=dict.fromkeys(arms, 0), seed=seed, name="strategies")
        samples = read_lines(out / "strategies-samples.jsonl")
        groups = read_lines(out / "strategies-groups.jsonl")
        result["cohorts"][cohort] = dict(functional=functional, samples=samples, groups=groups,
                                         cells=paired(samples, groups, pairs))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("policy", choices=VARIANTS)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-deque-search-clocks")
    p.add_argument("--products", type=Path, help="reuse a complete source-built product directory")
    p.add_argument("--historical-core", type=Path)
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--cohorts", choices=("historical", "shipping"), nargs="+", default=["historical", "shipping"])
    p.add_argument("--cpu", type=int)
    p.add_argument("--seed", type=int)
    p.add_argument("--target-ms", type=int)
    p.add_argument("--full", action="store_true", help="all 64 original geometries and 175-ms calibration")
    p.add_argument("--check", action="store_true", help="check complete frames, heap events and refusals without timed groups")
    p.add_argument("--prepare", action="store_true", help="build all source treatments, layouts and controls")
    p.add_argument("--regrade", action="store_true", help="regrade every original child and paired TSV cell without an SDK")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-deque-search-") as tmp:
        result = run(args, Path(tmp))
    body = (json.dumps(result, separators=(",", ":")) + "\n").encode()
    if args.out:
        args.out.write_bytes(gzip.compress(body, mtime=0) if args.out.suffix == ".gz" else body)
    else:
        print(body.decode(), end="")


if __name__ == "__main__":
    main()
