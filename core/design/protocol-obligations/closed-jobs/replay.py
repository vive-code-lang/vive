"""Build the proof and its native checker in a fresh directory, then replay the cases."""
import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


here = Path(__file__).resolve().parent
core = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", type=Path, default=shutil.which("lean"))
parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
args.out.mkdir(parents=True, exist_ok=True)
toolchain = args.lean.resolve().parent


def run(command, env=None):
    return subprocess.run(command, env=env, text=True, capture_output=True, check=True)


with tempfile.TemporaryDirectory(prefix="vive-closed-jobs-") as temp:
    build = Path(temp)
    (build / "Vive").mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    modules = {
        **{name: (core, core / "Vive" / f"{name}.lean") for name in ("Resource", "Concurrent", "Transfer")},
        **{name: (here, here / f"{name}.lean") for name in ("ClosedJobs", "Screen")},
    }
    proof = (args.out / "proof.log").open("w")
    with proof:
        for name, (root, source) in modules.items():
            olean = (build / "Vive" if root == core else build) / f"{name}.olean"
            result = run([args.lean, "-R", root, "-o", olean, "-c", build / f"{name}.c", source], env)
            proof.write(result.stdout + result.stderr)
            run([toolchain / "leanc", "-O3", "-DNDEBUG", "-c", build / f"{name}.c",
                 "-o", build / f"{name}.o"], env)
    exe = build / "closed-screen"
    run([toolchain / "leanc", "-O3", *(build / f"{name}.o" for name in modules), "-o", exe], env)
    shapes = [("handoff", k) for k in range(6)] + [("race", 0), ("distinct", 0)]
    ids = [0, 19, 1000003, 19, 0, 1000003, 0, 19, 1000003]
    with (args.out / "baseline.tsv").open("w", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(("block", "shape", "spectators", "id", "jobs", "budget", "accepted", "checker_ns",
                         "nodes", "finished", "stranded", "failed", "exhausted"))
        for block, ident in enumerate(ids):
            offset = block % len(shapes)
            order = shapes[offset:] + shapes[:offset]
            for shape, k in reversed(order) if block % 2 else order:
                row = run(["taskset", "-c", str(args.cpu), exe, shape, str(k), str(ident)], env)
                writer.writerow([block, *row.stdout.rstrip().split("\t")])
