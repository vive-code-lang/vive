"""Time independent source processes and per-entry tasks on the same FFmpeg exports."""

import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random
import subprocess
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bench import workload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent", required=True, type=Path, help="serial export-many compiler")
    parser.add_argument("--candidate", required=True, type=Path, help="concurrent export-many compiler")
    parser.add_argument("--reference", required=True, type=Path, help="independent single-export compiler")
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cycles", type=int, default=4, help="six balanced blocks per cycle")
    args = parser.parse_args()
    singles, groups = workload(args.source_root.resolve())
    outputs = args.out.resolve()
    control = outputs / "reference"
    control.mkdir(parents=True, exist_ok=True)
    for source, proc, symbol, *flags in singles:
        with (control / (symbol + ".c")).open("wb") as stream:
            subprocess.run([args.reference, "export", source, proc, symbol, *flags], stdout=stream, check=True)
    names = [symbol + ".c" for _, _, symbol, *_ in singles]
    expected = {name: (control / name).read_bytes() for name in names}
    compilers = {"serial": args.parent, "inner": args.candidate}
    modes = [(mode, jobs) for jobs in (1, 2, 4) for mode in compilers]

    with (outputs / "samples.tsv").open("w", buffering=1) as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("phase", "block", "position", "emitter", "workers", "elapsed_ns"))

        def stage(phase, block, position, mode, jobs):
            dest = outputs / f"{mode}-{jobs}"
            dest.mkdir(exist_ok=True)
            for name in expected:
                (dest / name).unlink(missing_ok=True)

            def emit(item):
                (source, flags), pairs = item
                subprocess.run([compilers[mode], "export-many", source, dest, *pairs, *flags], check=True)

            start = perf_counter_ns()
            with ThreadPoolExecutor(max_workers=jobs) as pool:
                list(pool.map(emit, groups.items()))
            writer.writerow((phase, block, position, mode, jobs, perf_counter_ns() - start))
            for name, data in expected.items():
                if (dest / name).read_bytes() != data:
                    raise ValueError(f"{mode}/{jobs} produced different bytes for {name}")

        for pos, mode in enumerate(modes, 1):
            stage("warmup", 0, pos, *mode)
        rng = random.Random(20261026)
        for cycle in range(args.cycles):
            order = modes[:]
            rng.shuffle(order)
            shifts = list(range(6))
            rng.shuffle(shifts)
            for row, shift in enumerate(shifts, 1):
                # All six arms occupy every position once per cycle.
                for pos, column in enumerate((0, 1, 5, 2, 4, 3), 1):
                    stage("measure", 6 * cycle + row, pos, *order[(column + shift) % 6])
    print(f"{len(expected)} exports matched in all stages. Samples in {outputs / 'samples.tsv'}")


if __name__ == "__main__":
    main()
