"""Time complete mirror exports from nativeC executables or their saved C output.

Use --out DIR --cpu N --kernel NAME PATH once per compiler or C file. The
driver includes the private input copy, both allocations and both releases.
"""

import argparse
import csv
import itertools
import os
from pathlib import Path
import random
import statistics
import subprocess

from check import CORE, HERE, MASK, mirror_result


def build(out, name, source):
    c = out / f"{name}.c"
    if source.suffix == ".c":
        if source != c:
            c.write_bytes(source.read_bytes())
    else:
        c.write_bytes(subprocess.check_output([source, "export", HERE / "mirror.vive", "mirror", "vive_mirror"]))
    cc = ["clang", "-O3", "-march=x86-64-v3", "-std=c11", "-I", CORE / "runtime"]
    subprocess.run([*cc, "-S", "-masm=intel", c, "-o", c.with_suffix(".s")], check=True)
    subprocess.run([*cc, "-pthread", "-Dvive_prefix=vive_mirror",
                    HERE.parent / "workloads" / "driver.c", out / "unused-walk.c",
                    c, CORE / "runtime/runtime.c", "-o", out / name], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--kernel", required=True, nargs=2, action="append", metavar=("NAME", "PATH"))
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    # The shared driver also supports the walk workload. This benchmark always selects its buffer entry.
    (out / "unused-walk.c").write_text('#include "runtime.h"\n#include <stdlib.h>\n'
        'bool bench_walk(bool b, uint64_t *x, uint64_t *y) { abort(); }\n')
    for name, path in args.kernel:
        build(out, name, Path(path).resolve())
    names = [name for name, _ in args.kernel]
    rng = random.Random(1109)
    orders = list(itertools.permutations(names))
    orders *= max(1, 12 // len(orders))
    rng.shuffle(orders)
    os.sched_setaffinity(0, {args.cpu})
    rows = []
    for trial, order in enumerate(orders):
        for n, calls in ((4096, 256), (131072, 12)):
            seed = rng.getrandbits(64)
            words = [n]
            value = seed
            for _ in range(n - 1):
                value = (value * 6364136223846793005 + 1442695040888963407) & MASK
                words.append(value)
            expected = mirror_result(words)
            for position, name in enumerate(order):
                command = [out / name, "prefix", str(n), str(n), str(seed), str(calls), "0"]
                ok, _, digest, ns = map(int, subprocess.check_output(command, text=True).split())
                assert ok and digest == expected, (name, n, seed)
                rows.append((trial, position, name, n, seed, calls, ns))
    with (out / "timings.tsv").open("w") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(["trial", "position", "kernel", "words", "seed", "calls", "elapsed_ns"])
        writer.writerows(rows)
    for n in (4096, 131072):
        for name in names:
            times = [ns / calls for _, _, method, words, _, calls, ns in rows if method == name and words == n]
            print(f"{n} words {name}: {statistics.median(times):.1f} ns/call")


if __name__ == "__main__":
    main()
