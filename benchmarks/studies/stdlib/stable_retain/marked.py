#!/usr/bin/env python3
"""Collect guest instructions inside each of the six resident retain workers."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
KERNEL = "std_btree_retain_region"
ARMS = ("before", "after", "cpp", "rust")
SHAPES = tuple(kind + "-" + choice for kind in ("map", "set") for choice in ("keep", "remove", "half"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepared", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="retain-marks-", dir=out) as tmp:
        prepared, built = Path(tmp) / "prepared", Path(tmp) / "built"
        shutil.copytree(args.prepared, prepared)
        marker = prepared / "kernels" / KERNEL / "region.c"
        source = marker.read_text()
        source = source.replace("if (active) start_ns = now();",
                                "if (active) { start_ns = now(); CALLGRIND_TOGGLE_COLLECT; }")
        source = source.replace("else elapsed_ns = now() - start_ns;",
                                "else { CALLGRIND_TOGGLE_COLLECT; elapsed_ns = now() - start_ns; }")
        marker.write_text("#include <valgrind/callgrind.h>\n" + source)
        names = ["btree-retain-region-" + shape for shape in SHAPES]
        subprocess.run([ROOT / "benchmarks/bench", "check", *names, "--prepared", prepared, "--out", built],
                       check=True, stdout=subprocess.DEVNULL)
        checks = json.loads((built / "verification.json").read_text())
        product = built / "native" / KERNEL
        rows = []
        for shape in SHAPES:
            for arm in ARMS:
                profile = out / (shape + "-" + arm + ".callgrind")
                command = ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--cache-sim=no",
                           "--branch-sim=no", "--callgrind-out-file=" + str(profile), product / "driver", shape,
                           product / (arm + ".so"), "vive_bench_" + KERNEL, "0", "20261102"]
                subprocess.run(command, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                total = next(int(line.split()[1]) for line in profile.read_text().splitlines() if line.startswith("totals:"))
                rows.append({"shape": shape, "arm": arm, "residents": 1024, "marked_guest_instructions": total})
    report = {"cpu": checks["host"]["cpu"], "compilers": checks["compilers"],
              "scope": "One retain operation on 1,024 already populated keys. Identical clock provider toggles at entry and exit. Full result checked after the mark.",
              "rows": rows}
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
