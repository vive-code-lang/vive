"""Time nativeC parsing, checking and emitting C for checked owner-access programs."""

import argparse
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time


CORE = Path(__file__).resolve().parents[3]
GENERATED = ("straight", "same", "join", "unknown", "distinct-join")
ORDINARY = {
    "walk": [CORE / "bench/ordinary/walk.vive"],
    "tree": [CORE / "bench/native/tree.vive"],
    "vector": [CORE / "bench/collections/vector.vive"],
    "prefix": ["export", CORE / "bench/optimizer/workloads/prefix.vive", "prefix_digest", "vive_prefix"],
}


def generate(kind, n, work):
    """Use N indexed stores, then optionally dispatch to N arms that reconverge."""
    exported = kind in ("unknown", "distinct-join")
    if exported:
        lines = ["proc sweep in slab:owner result ok slab:owner result:word err slab:owner result:word"]
    else:
        lines = ["proc main in slab result ok result:word err -", f"  alloc slab {n + 1} else failed"]
    lines.append("  set result 0")
    indices = [0] * n if kind == "same" else range(n)
    lines.extend(f"  store slab {i} {i + 1} else discard" for i in indices)

    if kind in ("join", "distinct-join"):
        for i in range(n - 1):
            lines.extend([f"  branch arm{i} tail{i}", f"tail{i}:"])
        lines.append(f"  jump arm{n - 1}")
        for i in range(n):
            lines.append(f"arm{i}:")
            if kind == "distinct-join":
                lines.append(f"  store slab {n + i} {i} else discard")
            lines.extend([f"  add result result {i}", "  jump joined"])
        lines.append("joined:")

    lines.append("  load result slab 0 else discard")
    if not exported:
        lines.append("  release slab")
    lines.extend(["  return ok", "discard:"])
    if not exported:
        lines.extend(["  cleanup", "failed:"])
    lines.extend(["  return err", "end"])
    source = work / f"{kind}-{n}.vive"
    source.write_text("\n".join(lines) + "\n")
    return ["export", source, "sweep", "vive_sweep"] if exported else [source]


def measure(cmd):
    start = time.perf_counter()
    with subprocess.Popen(cmd, stdout=subprocess.DEVNULL) as process:
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        wall = time.perf_counter() - start
    return [process.returncode, round(1000 * wall, 3),
            round(1000 * (usage.ru_utime + usage.ru_stime), 3), usage.ru_maxrss / 1024]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", action="append", type=Path, help="nativeC binary; repeat to compare")
    parser.add_argument("--cases", nargs="+", choices=[*GENERATED, *ORDINARY], default=[*GENERATED, *ORDINARY])
    parser.add_argument("--sizes", nargs="+", type=int, default=[128, 256, 512, 1024])
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--cpu", type=int, help="pin all compiler runs to this logical CPU")
    parser.add_argument("--timeout", type=int, default=30, help="seconds per compiler invocation")
    args = parser.parse_args()
    if any(n < 1 for n in args.sizes) or args.samples < 1:
        parser.error("sizes and samples must be positive")
    compilers = [p.resolve() for p in (args.compiler or [CORE / ".lake/build/bin/nativeC"])]
    rng = random.Random(719)
    csvout = csv.writer(sys.stdout)
    csvout.writerow(["case", "size", "compiler", "sample", "exit", "wall_ms", "cpu_ms", "peak_mib"])
    failed = False
    with tempfile.TemporaryDirectory(prefix="vive-scaling-") as tmp:
        work = Path(tmp)
        for kind in args.cases:
            for n in ([1] if kind in ORDINARY else args.sizes):
                cli = ORDINARY[kind] if kind in ORDINARY else generate(kind, n, work)
                for sample in range(args.samples):
                    order = compilers.copy()
                    rng.shuffle(order)
                    for binary in order:
                        cmd = ["timeout", "--kill-after=2", str(args.timeout)]
                        if args.cpu is not None:
                            cmd.extend(["taskset", "-c", str(args.cpu)])
                        row = measure([*cmd, binary, *cli])
                        csvout.writerow([kind, n, binary, sample, *row])
                        sys.stdout.flush()
                        failed |= row[0] != 0
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
