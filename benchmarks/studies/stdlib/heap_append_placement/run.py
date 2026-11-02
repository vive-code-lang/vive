"""Time the original heap backing and glibc trim treatments through their complete lifecycle."""
import argparse
from collections import Counter, defaultdict
from contextlib import redirect_stdout
import csv
import gzip
from importlib import import_module
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.heap_append_allocation.prepare import ORIGINAL, KINDS, POLICIES, checked_client, options, program, source_tree
from benchmarks.toolchain_sources import archive, issuer_lock

TIMINGS = ROOT / "benchmarks/studies/stdlib/queues/receipts/heap-append/placement"
ARMS = {"backing": tuple(POLICIES), "trim": ("vive", "geo", "vive_high", "geo_high")}
MASK = (1 << 64) - 1


def observer(args):
    tree = args.cache / "clock-operator" / ORIGINAL
    with issuer_lock(tree):
        if not tree.is_dir():
            with tempfile.TemporaryDirectory(dir=tree.parent) as temp:
                source = Path(temp) / "source"
                source.mkdir()
                paths = ["core/bench/algorithms/measure.py", "core/bench/heap-append/measure.py", "core/bench/lifecycles.py"]
                archive(args.repo, ORIGINAL, paths, source)
                source.rename(tree)
    sys.path.insert(0, str(tree / "core"))
    return import_module("bench.algorithms.measure"), import_module("bench.heap-append.measure").digest


def allocator(scope, arm):
    if scope == "backing":
        return {}
    return {"MALLOC_MMAP_THRESHOLD_": "2097152", "MALLOC_TOP_PAD_": "131072",
            "MALLOC_TRIM_THRESHOLD_": "8388608" if arm.endswith("_high") else "131072"}


def grade(out, scope, oracle, pilot_stages=2):
    arms = ARMS[scope]
    with (out / "timings.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    with gzip.open(out / "dispatch.jsonl.gz", "rt") as f:
        events = [json.loads(line) for line in f]
    starts = [e for e in events if e["event"] == "launch"]
    ends = {e["pid"]: e for e in events if e["event"] == "output"}
    if len({s["pid"] for s in starts}) != len(starts) or len(starts) != len(ends):
        raise ValueError("child launch/output PID sets differ")
    cases = {(r["case"], int(r["n"]), int(r["mode"])) for r in rows}
    cpu = int(rows[0]["cpu"])
    if len(rows) != 24 * len(arms) * len(cases):
        raise ValueError("the full timing table differs from the original permutation grid")
    pilots = len(cases) * len(arms) * pilot_stages
    if len(starts) != pilots + len(rows):
        raise ValueError("the physical tape differs from the selected calibration schedule")
    calibration = Counter()
    groups = defaultdict(list)
    paired = defaultdict(list)
    durations = defaultdict(list)
    for i, start in enumerate(starts):
        end = ends[start["pid"]]
        command, sn, sm, sr = start["argv"]
        kind, arm = Path(command).name.split("-")
        n, mode, repeats = map(int, (sn, sm, sr))
        digest, elapsed = map(int, end["stdout"].split())
        want = oracle(kind, n, mode)
        if (start["mask"] != [cpu] or end["status"] or end["stderr"] or end["ns"] < start["ns"] or elapsed <= 0
                or digest != want * repeats & MASK or start.get("allocator", {}) != allocator(scope, arm)):
            raise ValueError((start["pid"], kind, n, mode, arm))
        if i < pilots:
            calibration[(kind, n, mode), arm] += 1
            continue
        r = rows[i - pilots]
        expected = (kind, n, mode, arm, repeats, elapsed, want, start["mask"])
        actual = (r["case"], int(r["n"]), int(r["mode"]), r["app"], int(r["repeats"]),
                  int(r["elapsed_ns"]), int(r["digest"]), [int(r["cpu"])])
        if actual != expected:
            raise ValueError((start["pid"], actual, expected))
        key = kind, n, mode
        groups[key, int(r["block"])].append((int(r["position"]), arm, repeats, elapsed))
        durations[key, arm].append(elapsed / repeats)
    if any(calibration[cell, arm] != pilot_stages for cell in cases for arm in arms):
        raise ValueError("pilot cells differ from the full interval grid")
    order_set = set(itertools.permutations(arms))
    for cell in sorted(cases):
        observed = set()
        for block in range(24):
            values = groups[cell, block]
            if [r[0] for r in values] != list(range(4)) or len({r[2] for r in values}) != 1:
                raise ValueError((cell, block, values))
            observed.add(tuple(r[1] for r in values))
            times = {r[1]: r[3] for r in values}
            for arm in arms[1:]:
                paired[cell, arm].append(times[arm] / times["vive"])
        if observed != order_set:
            raise ValueError((cell, "missing arm order"))
    ratios = [{"case": cell[0], "n": cell[1], "mode": cell[2], "arm": arm,
               "quartiles": statistics.quantiles(values, method="inclusive")}
              for (cell, arm), values in sorted(paired.items())]
    medians = [{"case": cell[0], "n": cell[1], "mode": cell[2], "arm": arm, "ns_per_lifecycle": statistics.median(values)}
               for (cell, arm), values in sorted(durations.items())]
    return {"cells": len(cases), "full_intervals": len(rows), "calibration_children": pilots,
            "physical_children": len(starts), "balanced_blocks": len(groups), "ratios": ratios, "arm_medians": medians}


def original(out, scope, oracle):
    base = TIMINGS / ("trim" if scope == "trim" else "")
    (out / "timings.tsv").write_bytes(gzip.decompress((base / "timings.tsv.gz").read_bytes()))
    (out / "dispatch.jsonl.gz").write_bytes((HERE / "inputs" / (scope + "-dispatch.jsonl.gz")).read_bytes())
    result = grade(out, scope, oracle)
    with gzip.open(HERE / "inputs" / (scope + "-ratios.tsv.gz"), "rt") as f:
        expected = {(r["case"], int(r["n"]), int(r["mode"]), r["arm"]): [float(r[k]) for k in ("q1", "median", "q3")]
                    for r in csv.DictReader(f, delimiter="\t")}
    actual = {(r["case"], r["n"], r["mode"], r["arm"]): r["quartiles"] for r in result["ratios"]}
    if actual != expected:
        raise ValueError("the regraded child intervals differ from the original ratio table")
    return dict(result, original_ratio_fields=3 * len(actual))


def run(args, out, sampler, oracle):
    arms = ARMS[args.scope]
    if args.scope == "trim":
        modes = [("append_words", 1)] if args.profile == "quick" else [("append_words", m) for m in (1, 2)]
        sizes = (65536,)
    elif args.profile == "quick":
        modes, sizes = [("append_words", 1), ("append_owners", 3)], (65536,)
    else:
        modes, sizes = [(kind, m) for kind in KINDS for m in range(4)], (4096, 65536)
    started = time.monotonic_ns()
    for kind in dict.fromkeys(kind for kind, _ in modes):
        for arm in arms:
            exe = program(args, kind, arm.removesuffix("_high"), False)
            (out / (kind + "-" + arm)).symlink_to(exe.resolve())
    setup = time.monotonic_ns() - started
    env = {k: v for k, v in os.environ.items() if not k.startswith("MALLOC_") and k != "GLIBC_TUNABLES"}
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    target = args.target_ms if args.target_ms is not None else {"quick": None, "all": 10, "original": 180}[args.profile]
    repeats = (4 if args.scope == "trim" else 1) if target is None else 1
    with gzip.open(out / "dispatch.jsonl.gz", "wt") as f:
        def event(**row):
            print(json.dumps(row, separators=(",", ":")), file=f, flush=True)

        def child(*argv):
            argv = [str(s) for s in argv]
            settings = allocator(args.scope, Path(argv[0]).name.split("-")[1])
            start = time.time_ns()
            p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env={**env, **settings})
            event(event="launch", ns=start, pid=p.pid, argv=argv, mask=sorted(os.sched_getaffinity(p.pid)), allocator=settings)
            stdout, stderr = p.communicate()
            event(event="output", ns=time.time_ns(), pid=p.pid, status=p.returncode, stdout=stdout, stderr=stderr)
            completed = subprocess.CompletedProcess(argv, p.returncode, stdout, stderr)
            completed.check_returncode()
            return completed

        sampler.SIZES, sampler.run = sizes, child
        event(event="driver", ns=time.time_ns(), pid=os.getpid(), mask=sorted(os.sched_getaffinity(0)))
        with (out / "source-summary.txt").open("w") as summary, redirect_stdout(summary):
            sampler.measure(out, cpu, modes, oracle=oracle, repeats=repeats, apps=arms, target_ms=target)
        event(event="driver_exit", ns=time.time_ns(), status=0)
    return dict(grade(out, args.scope, oracle, 1 if target is None else 2), cpu=cpu, target_ms=target,
                fixed_repeats=repeats if target is None else None, actor_setup_ns=setup,
                compiler=args.compiler, profile=args.profile)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scope", choices=ARMS)
    options(p)
    p.add_argument("--profile", choices=("quick", "all", "original"), default="quick")
    p.add_argument("--history-only", action="store_true")
    p.add_argument("--sources-only", action="store_true", help="stage the original clock and four checked source policies")
    p.add_argument("--cpu", type=int)
    p.add_argument("--target-ms", type=int)
    p.add_argument("--artifacts", type=Path, help="new directory for child receipts, full timings and paired results")
    args = p.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    sampler, oracle = observer(args)
    if args.sources_only:
        tree = source_tree(args)
        print(json.dumps({"clock": sampler.__file__, "clients": [str(checked_client(tree, kind, arm))
                                                                  for kind in KINDS for arm in POLICIES]}, indent=2))
        return
    with tempfile.TemporaryDirectory(prefix="vive-heap-placement-") as temp:
        out = (args.artifacts or Path(temp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        result = original(out, args.scope, oracle) if args.history_only else run(args, out, sampler, oracle)
        result["scope"] = args.scope
        text = json.dumps(result, indent=2) + "\n"
        (out / "report.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
