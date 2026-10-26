"""Measure complete copied-buffer calls on paired runtime inputs."""

import argparse
import csv
import os
from pathlib import Path
from random import Random
from statistics import median
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def build(work, name, snapshot):
    compiler = snapshot / "nativeC"
    runtime = snapshot / "runtime"
    source = work / f"{name}.c"
    source.write_bytes(subprocess.check_output([compiler, "export", HERE / "digest.vive",
                                                "saved_digest", "vive_saved_digest"]))
    exe = work / name
    subprocess.run([os.environ.get("CC", "clang"), "-O3", "-std=c11", "-march=x86-64-v3",
                    "-pthread", "-I", runtime, source, runtime / "runtime.c", HERE / "driver.c",
                    "-o", exe], check=True)
    return exe


def sample(exe, cpu, payload, count, seed, calls):
    flags = list(map(str, (payload, count, seed, calls)))
    text = subprocess.check_output(["taskset", "-c", str(cpu), exe, *flags], text=True)
    status, word, elapsed = map(int, text.split())
    return status, word, elapsed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--before", required=True, type=Path, help="snapshot containing nativeC and runtime/")
    ap.add_argument("--after", required=True, type=Path)
    ap.add_argument("--cpu", required=True, type=int)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--blocks", default=24, type=int)
    opt = ap.parse_args()
    # Same owned copy, allocation, checks and release in both compilers.
    cases = [(256, 256, 512), (4096, 4096, 64), (131072, 131072, 3),
             (4096, 4097, 64), (4096, 0, 128)]
    rng = Random(3317)
    rows = []
    with tempfile.TemporaryDirectory(prefix="vive-saved-bench-") as tmp:
        binaries = [build(Path(tmp), name, root.resolve()) for name, root in
                    (("before", opt.before), ("after", opt.after))]
        for p, n, calls in cases:
            for exe in binaries:
                sample(exe, opt.cpu, p, n, 17, calls)
        for block in range(opt.blocks):
            order = list(range(len(cases)))
            rng.shuffle(order)
            for index in order:
                payload, count, calls = cases[index]
                seed = rng.randrange(2**64)
                ids = (0, 1) if (index + block) % 2 == 0 else (1, 0)
                a, b = [sample(binaries[i], opt.cpu, payload, count, seed, calls) for i in ids]
                assert a[:2] == b[:2]
                elapsed = (a[2], b[2]) if ids[0] == 0 else (b[2], a[2])
                rows.append((block, payload, count, seed, calls, ids[0], a[0], a[1], *elapsed))
    with opt.out.open("w") as file:
        w = csv.writer(file, delimiter="\t", lineterminator="\n")
        w.writerow(("block", "payload", "count", "seed", "calls", "first", "status", "result",
                    "before_ns", "after_ns"))
        w.writerows(rows)
    for p, n, calls in cases:
        costs = [(r[-2] / calls, r[-1] / calls) for r in rows if r[1:3] == (p, n)]
        print(p, n, "median ns/call", *(round(median(x), 2) for x in zip(*costs)),
              "paired after/before", round(median(b / a for a, b in costs), 4))


if __name__ == "__main__":
    main()
