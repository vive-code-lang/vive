"""Measure complete heap append allocation events or whole-process Linux syscalls."""
import argparse
import csv
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import ROOT, options, program

INPUT = HERE / "inputs"
OLD_COUNTS = ROOT / "benchmarks/studies/stdlib/queues/receipts/heap-append/placement/allocator/allocations.tsv.gz"
COUNTERS = ("malloc", "calloc", "realloc_null", "releases", "resizes", "payload_16_bytes")
SYSCALLS = ("brk", "mmap", "mremap", "munmap")
MASK = (1 << 64) - 1


def json_lines(name):
    with gzip.open(INPUT / (name + ".jsonl.gz"), "rt") as stream:
        return [json.loads(line) for line in stream]


@cache
def digest(kind, n):
    # The original odd multiplier permutes the ranks modulo each power-of-two n.
    h = 0
    for value in range(n - 1, max(-1, n - 17), -1):
        h = (h * 33 + value) & MASK
        if kind == "append_owners":
            h = (h * 33 + (value ^ 90)) & MASK
    return h


def check_output(kind, n, repeats, output):
    value, elapsed = map(int, output.split())
    if value != (digest(kind, n) * repeats) & MASK or elapsed < 0:
        raise ValueError((kind, n, repeats, output))
    return value


def allocations(output):
    lines = output.splitlines()
    groups = {}
    for line in lines[:-1]:
        tag, size, prior, moved = line.split()
        if tag != "r":
            raise ValueError(line)
        key = (int(prior), int(size))
        events = groups.setdefault(key, [0, 0])
        events[0] += 1
        events[1] += int(moved)
    counters = dict(zip(COUNTERS, map(int, lines[-1].split()), strict=True))
    rows = [{"old_nonnull": old, "bytes": size, "requests": n, "moves": moves,
             "in_place": n - moves if old else 0} for (old, size), (n, moves) in sorted(groups.items())]
    return {"counters": counters, "reallocations": rows}


def syscall_counts(trace):
    calls = Counter(re.findall(r"^(brk|mmap|mremap|munmap)\(", trace, re.M))
    return {name: calls[name] for name in SYSCALLS}


def allocation_jobs():
    with gzip.open(OLD_COUNTS, "rt") as stream:
        table = list(csv.DictReader(stream, delimiter="\t"))
    recorded = []
    jobs = []
    for process in json_lines("dispatch"):
        if len(process["argv"]) != 4:
            continue
        exe, n, mode, repeats = process["argv"]
        kind, arm = Path(exe).name.split("-")
        values = list(map(int, (n, mode, repeats)))
        witness = check_output(kind, values[0], values[2], process["stdout"])
        counts = allocations(process["stderr"])
        for entry in counts["reallocations"]:
            recorded.append(dict(case=kind, n=n, mode=mode, arm=arm, repeats=repeats,
                                 **{k: str(v) for k, v in entry.items()}))
        jobs.append(dict(name=f"{kind}-{n}-m{mode}-{arm}-r{repeats}", kind=kind, arm=arm, argv=values,
                         original=counts, digest=witness,
                         default=(repeats == "1" and ((kind, n, mode) == ("append_words", "65536", "1")
                                  or (kind, n, mode) == ("append_owners", "4096", "3")))))
    if recorded != table:
        raise ValueError("the original realloc events and allocation table disagree")
    return jobs


def syscall_jobs():
    jobs = []
    for policy in ("default", "fixed"):
        traces = {Path(r["file"]).stem: syscall_counts(r["stderr_trace"]) for r in json_lines(policy + "-strace")}
        with (INPUT / (policy + "-calls.tsv")).open() as stream:
            table = {r["run"]: {key: int(r[key]) for key in SYSCALLS} for r in csv.DictReader(stream, delimiter="\t")}
        if traces != table:
            raise ValueError(f"the {policy} syscall traces and count table disagree")
        for process in json_lines(policy + "-launches"):
            argv = process["argv"]
            name = Path(argv[argv.index("-o") + 1]).stem
            kind, arm = Path(argv[-4]).name.split("-")
            values = list(map(int, argv[-3:]))
            jobs.append(dict(name=policy + "-" + name, kind=kind, arm=arm, argv=values,
                             original=traces[name], allocator=process.get("allocator", {}),
                             digest=check_output(kind, values[0], values[2], process["stdout"]),
                             default=values[1] == 1))
    return jobs


def observe(args, job, exe, directory):
    n, mode, repeats = job["argv"]
    argv = [exe, str(n), str(mode), str(repeats)]
    env = {k: v for k, v in os.environ.items() if not k.startswith("MALLOC_") and k != "GLIBC_TUNABLES"}
    env.update(job.get("allocator", {}))
    trace = directory / (job["name"] + ".strace")
    if args.observer == "syscalls" and not args.check_only:
        argv = [args.strace, "-e", "trace=" + ",".join(SYSCALLS), "-o", trace, *argv]
    child = subprocess.run(argv, env=env, text=True, capture_output=True, check=True)
    value = check_output(job["kind"], n, repeats, child.stdout)
    fresh = None
    if not args.check_only:
        fresh = allocations(child.stderr) if args.observer == "realloc" else syscall_counts(trace.read_text())
    if args.traces:
        (directory / (job["name"] + ".stdout")).write_text(child.stdout)
        if child.stderr:
            (directory / (job["name"] + ".stderr.gz")).write_bytes(gzip.compress(child.stderr.encode(), mtime=0))
    return {"name": job["name"], "kind": job["kind"], "arm": job["arm"], "argv": job["argv"],
            "allocator": job.get("allocator", {}), "digest": value, "original": job["original"], "fresh": fresh}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("observer", choices=("realloc", "syscalls"))
    options(parser)
    parser.add_argument("--all", action="store_true", help="run the original 128 audit processes or 14 syscall panels")
    parser.add_argument("--case", action="append", help="substring of an original job name")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--archived-only", action="store_true", help="reconcile retained raw traces, tables and digests")
    parser.add_argument("--check-only", action="store_true", help="check the selected uninstrumented program outputs")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent independent processes")
    parser.add_argument("--strace", default="strace")
    parser.add_argument("--traces", type=Path, help="retain raw new process output and observer traces")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    jobs = allocation_jobs() if args.observer == "realloc" else syscall_jobs()
    if args.case:
        jobs = [j for j in jobs if any(s in j["name"] for s in args.case)]
    elif not (args.all or args.list):
        jobs = [j for j in jobs if j["default"]]
    if not jobs:
        raise ValueError("no original heap-append process matches this selection")
    if args.list or args.archived_only:
        for j in jobs:
            print(j["name"], j["argv"], j["digest"])
        print(f"{len(jobs)} original processes with independently checked digests and reconciled raw observations")
        return
    audit = args.observer == "realloc" and not args.check_only
    products = {(j["kind"], j["arm"]): None for j in jobs}
    for kind, arm in products:
        products[kind, arm] = program(args, kind, arm, audit)
    with tempfile.TemporaryDirectory() as temporary:
        directory = args.traces or Path(temporary)
        directory.mkdir(parents=True, exist_ok=True)
        def measure(j):
            return observe(args, j, products[j["kind"], j["arm"]], directory)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(measure, jobs))
    report = {"observer": args.observer, "compiler": args.compiler, "processes": len(rows),
              "observed": sum(r["fresh"] is not None for r in rows),
              "exact_original_count_sets": sum(r["fresh"] == r["original"] for r in rows), "rows": rows}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    if args.check_only:
        print(f"{len(rows)} uninstrumented complete digest checks")
    else:
        print(f"{len(rows)} complete digest checks, {report['observed']} fresh processes, "
              f"{report['exact_original_count_sets']} full counter sets equal the original")


if __name__ == "__main__":
    main()
