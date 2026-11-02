#!/usr/bin/env python3
"""Replay the flag-store/layout diagnostics and the occupied-run storage experiment."""
import argparse
import csv
from collections import deque
from functools import cache
import gzip
import json
import os
from pathlib import Path
import platform
import random
from statistics import quantiles
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.deque_occupancy.prepare import KINDS, OCC, staging, original_units, product, allocation_program

MASK = (1 << 64) - 1
FLAGS = {"occupancy": ("checked", "checked_store", "bounds_store", "rust"),
         "layout": ("bounds_store", "bounds", "payload", "rust")}


def word_hash(words):
    value = 14695981039346656037
    for word in words:
        value = ((value ^ word) * 1099511628211) & MASK
    value = ((value ^ (value >> 30)) * 13787848793156543929) & MASK
    value = ((value ^ (value >> 27)) * 10723151780598845931) & MASK
    return value ^ (value >> 31)


@cache
def oracle(kind, n, mode):
    if kind.startswith("iter"):
        return sum((1 + ((i * 2654435761 + 109) & MASK)) *
                   word_hash((2, i, i ^ 90) if kind == "iter_owners" else (i,))
                   for i in range(n)) & MASK
    ring = deque(range(n))
    ring.rotate(-(n // 4 * mode))
    ring.append(n)
    digest = 0
    for i in range(n + 1):
        value = ring.pop() if i & 1 else ring.popleft()
        digest = (33 * digest + value) & MASK
        if kind == "wrap_owners":
            digest = (33 * digest + (value ^ 90)) & MASK
    return digest


def load_tsv(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def read_children(path, family):
    with gzip.open(path, "rt") as stream:
        rows = [json.loads(line) for line in stream]
    for row in rows:
        n, mode, repeats = map(int, row["argv"][-3:])
        kind = "wrap_words" if family == "flags" else row["case"]
        observed, elapsed = map(int, row["stdout"].split())
        digest = oracle(kind, n, mode)
        if row["status"] or row["stderr"] or observed != digest * repeats & MASK:
            raise RuntimeError((kind, n, mode, row["arm"], row["pid"]))
        yield dict(case=row.get("cohort", row.get("case")), kind=kind, n=n, mode=mode,
                   arm=row["arm"], repeats=repeats, block=row["block"], position=row["position"],
                   pid=row["pid"], elapsed_ns=elapsed, digest=digest)


def block_table(rows):
    groups = {}
    for row in rows:
        if row["block"] >= 0:
            key = (row["case"], row["n"], row["mode"], row["block"])
            groups.setdefault(key, {})[row["arm"]] = row["elapsed_ns"]
    return groups


def recorded(inputs, family, phase):
    root = inputs / OCC / phase
    rows = list(read_children(root / "dispatch.jsonl.gz", family))
    timings = load_tsv(root / "timings.tsv")
    timed = [row for row in rows if row["block"] >= 0]
    if len(timed) != len(timings):
        raise RuntimeError(f"physical/table population mismatch in {phase}")
    for sample, row in zip(timings, timed, strict=True):
        for name in ("n", "mode", "arm", "block", "position", "repeats", "elapsed_ns", "digest"):
            if str(row[name]) != sample[name]:
                raise RuntimeError((phase, name, row, sample))
    groups = block_table(rows)
    ratios = []
    for row in load_tsv(root / "ratios.tsv"):
        case = row.get("cohort", row.get("case"))
        mode, n = int(row["mode"]), int(row.get("n", 65536))
        left, right = (s.strip() for s in row["ratio"].split("/"))
        q = quantiles([arms[left] / arms[right] for key, arms in groups.items()
                       if key[:3] == (case, n, mode)], method="inclusive")
        for value, name in zip(q, ("q1", "median", "q3"), strict=True):
            places = len(row[name].partition(".")[2])
            if f"{value:.{places}f}" != row[name]:
                raise RuntimeError((phase, case, mode, row["ratio"], name, value, row[name]))
        ratios.append(row)
    return dict(phase=phase, children=len(rows), timed=len(timed), ratios=ratios)


def bounded(family, controls, seed):
    rng = random.Random(seed)
    cells = [(case, "wrap_words", mode, FLAGS[case]) for case in FLAGS for mode in (2, 3)]
    if family == "runs":
        cells = [(kind, kind, mode, ("checked", "run", "target", "rust") if kind.startswith("wrap")
                  else ("checked", "run", "rust")) for kind, mode in zip(KINDS, (2, 3, 2, 3), strict=True)]
    if controls:
        cells = [(case, kind, mode, ("before", "after", "cpp", "rust")) for case, kind, mode, _ in cells]
    result = []
    for case, kind, mode, actors in cells:
        order = list(actors)
        rng.shuffle(order)
        for block in range(len(order)):
            for position, arm in enumerate(order[block:] + order[:block]):
                result.append(dict(case=case, kind=kind, n=65536, mode=mode, repeats=4,
                                   arm=arm, block=block, position=position))
    return result


def sibling(cpu):
    path = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
    siblings = set()
    for part in path.read_text().strip().split(","):
        first, _, last = part.partition("-")
        siblings.update(range(int(first), int(last or first) + 1))
    return next(iter(siblings - {cpu}), None)


def ticks(cpu):
    if cpu is None:
        return None
    line = next(line for line in Path("/proc/stat").read_text().splitlines() if line.startswith(f"cpu{cpu} "))
    values = list(map(int, line.split()[1:9]))
    return sum(values) - values[3] - values[4], values[3] + values[4]


def paired_ratios(rows, historical, controls):
    cells = {}
    for key, arms in block_table(rows).items():
        cells.setdefault(key[:3], []).append(arms)
    if controls:
        pairs = [(key, label) for key in cells
                 for label in ("after / before", "after / cpp", "after / rust", "cpp / rust")]
    else:
        pairs = [((r.get("cohort", r.get("case")), int(r.get("n", 65536)), int(r["mode"])),
                  r["ratio"]) for r in historical]
    ratios = []
    for key, label in pairs:
        if key not in cells:
            continue
        left, right = (s.strip() for s in label.split("/"))
        q1, mid, q3 = quantiles([arms[left] / arms[right] for arms in cells[key]], method="inclusive")
        case, n, mode = key
        ratios.append(dict(case=case, n=n, mode=mode, ratio=label, q1=q1, median=mid, q3=q3))
    return ratios


def source_checks(args, inputs, root, programs, out):
    with gzip.open(inputs / OCC / "run-metadata/source/build.jsonl.gz", "rt") as stream:
        original = [json.loads(line) for line in stream]
    audited = {(kind, arm): allocation_program(args, root, inputs, kind, program)
               for (kind, arm), program in programs.items() if arm in ("checked", "run", "target")}
    checked, pairs = 0, 0
    with (out / "source-checks.jsonl").open("w") as log:
        for i, saved in enumerate(original):
            path = Path(saved["argv"][0])
            kind, arm = path.parent.name, path.name.removesuffix("-audit")
            if (kind, arm) not in audited:
                continue
            audited_pair = path.name.endswith("-audit")
            members = [(saved, audited[kind, arm] if audited_pair else programs[kind, arm])]
            if audited_pair:
                members.append((original[i + 1], audited[kind, "checked"]))
                pairs += 1
            else:
                checked += 1
            for prior, program in members:
                n, mode, repeats = map(int, prior["argv"][-3:])
                argv = [str(program), str(n), str(mode), str(repeats)]
                proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                stdout, stderr = proc.communicate()
                digest = int(stdout.split()[0])
                expected = oracle(kind, n, mode) * repeats & MASK
                if (proc.returncode or digest != expected or digest != int(prior["stdout"].split()[0])
                        or stderr.split() != prior["stderr"].split()):
                    raise RuntimeError((argv, stdout, stderr, prior))
                print(json.dumps(dict(kind=kind, arm=arm, original_pid=prior["pid"], pid=proc.pid,
                                     argv=argv, stdout=stdout.strip(), components=stderr.split())), file=log)
    return dict(native_checks=checked, allocator_pairs=pairs, components_per_audit=6)


def fresh(args, inputs, root, phase, out):
    plan = (list(read_children(inputs / OCC / phase / "dispatch.jsonl.gz", args.family))
            if args.profile == "original" else bounded(args.family, args.profile == "controls", args.seed))
    units = original_units(inputs)
    programs = {(kind, arm): product(args, args.family, root, inputs, units, kind, arm)
                for kind, arm in dict.fromkeys((row["kind"], row["arm"]) for row in plan)}
    for (kind, arm), program in programs.items():
        for n, mode in ((0, 0), (7, 3), (65536, 2)):
            actual = subprocess.check_output([program, str(n), str(mode), "1"], text=True).split()
            if int(actual[0]) != oracle(kind, n, mode):
                raise RuntimeError((kind, arm, n, mode, actual))
    mate = sibling(args.cpu)
    rows = []
    with (out / "children.jsonl").open("w") as log:
        for offered in plan:
            row = {k: offered[k] for k in ("case", "kind", "n", "mode", "repeats", "arm", "block", "position")}
            n, mode, repeats = row["n"], row["mode"], row["repeats"]
            argv = [str(programs[row["kind"], row["arm"]]), str(n), str(mode), str(repeats)]
            before = ticks(mate)
            proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            stdout, stderr = proc.communicate()
            after = ticks(mate)
            digest, elapsed = map(int, stdout.split())
            expected = oracle(row["kind"], n, mode)
            if proc.returncode or stderr or digest != expected * repeats & MASK:
                raise RuntimeError((argv, proc.returncode, stdout, stderr))
            row.update(pid=proc.pid, argv=argv, status=proc.returncode, stdout=stdout.strip(),
                       elapsed_ns=elapsed, digest=expected,
                       sibling_jiffies=[a - b for a, b in zip(after, before)] if mate is not None else None)
            rows.append(row)
            print(json.dumps(row), file=log, flush=True)
    ratios = paired_ratios(rows, load_tsv(inputs / OCC / phase / "ratios.tsv"), args.profile == "controls")
    result = dict(phase=phase, host=platform.node(), cpu=args.cpu, sibling_cpu=mate,
                children=len(rows), timed=sum(r["block"] >= 0 for r in rows), ratios=ratios)
    if args.profile == "reissue" and args.family == "runs":
        result["source_qualification"] = source_checks(args, inputs, root, programs, out)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("flags", "runs"))
    parser.add_argument("--profile", choices=("quick", "recorded", "original", "reissue", "controls"), default="quick")
    parser.add_argument("--phase", choices=("short", "qualified", "steady-state"), default="qualified")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--core", action="append", default=[], metavar="ROLE=CORE")
    args = parser.parse_args()
    args.cores = {k: Path(v).resolve() for k,v in (s.split("=", 1) for s in args.core)}
    root = args.cache.resolve() / "deque-occupancy"
    inputs = staging(args.repo, root)
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix="vive-deque-occupancy-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    phase = args.phase if args.family == "flags" else "run-metadata"
    if args.profile == "recorded":
        phases = ("short", "qualified", "steady-state") if args.family == "flags" else (phase,)
        summaries = [recorded(inputs, args.family, name) for name in phases]
    else:
        args.cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {args.cpu})
        summaries = [fresh(args, inputs, root, phase, out)]
    result = dict(family=args.family, profile=args.profile, summaries=summaries)
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
