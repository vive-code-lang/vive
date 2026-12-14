"""Measure end-to-end nativeC cost on ordinary programs and wide cursor regions."""
import argparse
import csv
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from optimizer.scaling.run import ORDINARY, measure


def generated(kind, n, work):
    lines = ["pub proc sweep in data:owner result i j tmp ok data:owner result:word err data:owner result:word",
             "  set result 0", "  set tmp 0", "  set i 0", "  set j 0",
             "  owner.load i data 0 else failed", "  owner.load j data 1 else failed"]
    if kind == "unrelated":
        lines += ["  xor tmp tmp result"] * n
        lines += ["  owner.load result data i else failed", "  owner.store data j tmp else failed"]
    else:
        for k in range(n):
            lines += [f"  lt j i -> write{k} next{k}", f"write{k}:", "  owner.load result data i else failed",
                      "  owner.store data j result else failed", f"next{k}:", "  add i i 1"]
    lines += ["  clear tmp", "  clear i", "  clear j", "  return ok", "failed:",
              "  clear tmp", "  clear i", "  clear j", "  return err", "end"]
    source = work / f"{kind}-{n}.vive"
    source.write_text("\n".join(lines) + "\n")
    return ["export", source, "sweep", "vive_sweep"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", action="append", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--samples", type=int, default=12)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--sizes", type=int, nargs="+", default=[32, 256, 1024])
    parser.add_argument("--source", type=Path, action="append", default=[], help="additional executable .vive workload")
    parser.add_argument("--export", nargs=2, action="append", default=[], metavar=("SOURCE", "PROCEDURE"),
                        help="additional checked word-buffer export")
    args = parser.parse_args()
    compilers = [p.resolve() for p in args.compiler]
    os.sched_setaffinity(0, {args.cpu})
    rng = random.Random(7760)
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="vive-cursor-compile-") as tmp:
        work = Path(tmp)
        cases = dict(ORDINARY, compact=["export", HERE.parent / "holdout/compact.vive", "compact", "vive_compact"],
                     select_odd=["export", HERE / "select-odd.vive", "select_odd", "vive_select_odd"],
                     map=[CORE / "bench/collections/map.vive"])
        cases.update({p.stem: [p.resolve()] for p in args.source})
        cases.update({name: ["export", Path(src).resolve(), name, "vive_compile_probe"] for src,name in args.export})
        for kind in ["unrelated", "scatter"]:
            for n in args.sizes:
                cases[f"{kind}-{n}"] = generated(kind, n, work)
        for name, argv in cases.items():
            code = [subprocess.check_output([str(c), *argv], timeout=60) for c in compilers]
            print(name, "emitted C", [len(c) for c in code], "identical" if len(set(code)) == 1 else "changed", flush=True)
        samples = []
        with (args.out / "compile.tsv").open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(["case", "trial", "position", "compiler", "wall_ms", "cpu_ms", "peak_mib"])
            for trial in range(args.samples):
                for name in rng.sample(list(cases), len(cases)):
                    offset = trial % len(compilers)
                    order = compilers[offset:] + compilers[:offset]
                    for pos, compiler in enumerate(order):
                        status, wall, cpu, rss = measure([compiler, *cases[name]])
                        if status:
                            raise RuntimeError(f"{compiler} returned {status} for {name}")
                        row = [name, trial, pos, compiler.parent.name, wall, cpu, rss]
                        writer.writerow(row)
                        samples.append(row)
                out.flush()
        for name in cases:
            ms = [median(r[4] for r in samples if r[0] == name and r[3] == c.parent.name) for c in compilers]
            print(name, "median wall ms", ms)


if __name__ == "__main__":
    main()
