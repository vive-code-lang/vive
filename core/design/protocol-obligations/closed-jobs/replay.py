"""Prove the closed-group decisions, build native checkers, and measure the same group on each arm."""
import argparse
import csv
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


here = Path(__file__).resolve().parent
core = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", type=Path, default=shutil.which("lean"))
parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
args.out.mkdir(parents=True, exist_ok=True)
toolchain = args.lean.resolve().parent

all_arms = ("reference", "reduced", "cached")
reduced_arms = ("reduced", "cached")
cached_arm = ("cached",)
cells = [
    *(("handoff", k, all_arms) for k in range(6)),
    ("race", 0, all_arms), ("distinct", 0, all_arms),
    *(("chain", k, all_arms) for k in (1, 2, 3)),
    *(("pool", k, all_arms) for k in (1, 2)),
    *(("handoff", k, reduced_arms) for k in (32, 128, 512)),
    *(("chain", k, reduced_arms) for k in (4, 5, 6)),
    ("pool", 3, reduced_arms),
    *(("chain", k, cached_arm) for k in (8, 16, 32, 64)),
    *(("pool", k, cached_arm) for k in (4, 5, 6, 7)),
]
ledger = (args.out / "commands.jsonl").open("w")


def run(label, command, env=None, limit=None):
    argv = list(map(str, command))
    started = time.time_ns()
    proc = subprocess.Popen(argv, cwd=core, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    timed_out = False
    try:
        stdout, stderr = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        timed_out = True
        proc.kill()
        stdout, stderr = proc.communicate()
    ledger.write(json.dumps(dict(label=label, argv=argv, pid=proc.pid, start_ns=started, end_ns=time.time_ns(),
                                 exit=proc.returncode, timeout_s=limit, timed_out=timed_out,
                                 stdout=stdout, stderr=stderr)) + "\n")
    ledger.flush()
    if not timed_out and proc.returncode:
        raise RuntimeError(f"{label}\n{stdout}{stderr}")
    return None if timed_out else stdout


with ledger, tempfile.TemporaryDirectory(prefix="vive-closed-jobs-") as temp:
    build = Path(temp)
    (build / "Vive").mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    for label, command in (("source", ["git", "rev-parse", "HEAD"]), ("tracked", ["git", "status", "--short"]),
                           ("lean", [args.lean, "--version"]), ("leanc", [toolchain / "leanc", "--version"]),
                           ("host", ["lscpu"])):
        run(label, command, env)
    modules = {
        **{name: (core, core / "Vive" / f"{name}.lean") for name in ("Resource", "Concurrent", "Transfer")},
        **{name: (here, here / f"{name}.lean") for name in ("ClosedJobs", "Reduced", "Cached", "Screen")},
    }
    with (args.out / "proof.log").open("w") as proof:
        for name, (root, source) in modules.items():
            olean = (build / "Vive" if root == core else build) / f"{name}.olean"
            proof.write(run(f"proof/{name}", [args.lean, "-R", root, "-o", olean, "-c", build / f"{name}.c",
                                              source], env))
            run(f"object/{name}", [toolchain / "leanc", "-O3", "-DNDEBUG", "-c", build / f"{name}.c",
                                   "-o", build / f"{name}.o"], env)
    exe = build / "closed-screen"
    run("link", [toolchain / "leanc", "-O3", *(build / f"{name}.o" for name in modules), "-o", exe], env)
    command = ["taskset", "-c", args.cpu, exe]
    (args.out / "corpus.tsv").write_text("templates\tlocally_checked\taccepted\n" +
                                         run("corpus", [*command, "audit"], env))
    with (args.out / "comparison.tsv").open("w", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(("block", "method", "shape", "size", "id", "jobs", "budget", "accepted",
                         "checker_ns", "nodes", "finished", "stranded", "failed", "exhausted"))
        for block in range(12):
            ident = (0, 19, 1000003)[block % 3]
            order = list(range(block, len(cells))) + list(range(block))
            for i in reversed(order) if block % 2 else order:
                shape, k, methods = cells[i]
                orders = list(itertools.permutations(methods))
                for method in orders[(i + block) % len(orders)]:
                    row = run("comparison", [*command, method, shape, k, ident], env)
                    writer.writerow([block, *row.rstrip().split("\t")])
                    output.flush()
    with (args.out / "bounded.tsv").open("w", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(("method", "shape", "size", "id", "limit_s", "outcome", "checker_ns"))
        for method, shape, k in (("reference", "pool", 3), ("reduced", "pool", 4), ("reduced", "chain", 8)):
            for ident in (0, 19, 1000003):
                row = run("bounded", [*command, "decision", method, shape, k, ident], env, limit=6)
                writer.writerow([method, shape, k, ident, 6, "timeout" if row is None else "completed",
                                 "" if row is None else row.rstrip().split("\t")[-1]])
                output.flush()
