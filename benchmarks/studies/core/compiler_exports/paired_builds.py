# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare native package builds with each compiler's own source generator."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import random
import runpy
import shutil
from statistics import median
import tempfile

from package_graphs import ROOT, build, native_source, verify
from benchmarks.measure import host, median_interval, orders

SHAPES = dict(chain=96, fanout=96, checked=16, wrapping=16, inputs=16, values=16, records=18)
STEPS = dict(cold=7, first_edit=8, next_edit=9, unchanged=9, restore=7)
GENERATOR = Path(__file__).with_name("package_graphs.py").resolve().relative_to(ROOT)


def block(work, shape, size, tools, clients, order):
    entries, _ = native_source(shape, size)
    sources = {}
    for arm in tools:
        project = shutil.copytree(clients / arm, work / arm)
        sources[arm] = (project / "lib.vive").read_text()
    for step, delta in STEPS.items():
        samples = {}
        for arm in order:
            project = work / arm
            if step not in ("cold", "unchanged"):
                (project / "lib.vive").write_text(sources[arm].replace(" 7\n", f" {delta}\n"))
            library = project / "client.so"
            samples[arm] = build(tools[arm], project, project / "cache", library)
            # Give dlopen a fresh path without changing the compiler's output path.
            copy = project / f"{step}.so"
            shutil.copyfile(library, copy)
            verify(copy, entries, shape, size, delta)
        yield dict(shape=shape, size=size, step=step, delta=delta, order=order, samples=samples)
        order = order[::-1]


def report(rows):
    result = []
    for (shape, step), samples in rows.items():
        for clock in ("wall_seconds", "cpu_seconds"):
            times = {arm: [s[arm][clock] for s in samples] for arm in ("before", "after")}
            ratios = [a / b for a, b in zip(times["after"], times["before"])]
            result.append(dict(shape=shape, size=SHAPES[shape], step=step, clock=clock,
                               before=median(times["before"]), after=median(times["after"]),
                               ratio=median(ratios), interval95=median_interval(ratios)))
    return sorted(result, key=lambda r: (r["clock"], -r["ratio"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arm in ("before", "after"):
        parser.add_argument("--" + arm, nargs=2, type=Path, metavar=("TREE", "VIVE"), required=True)
    parser.add_argument("--shapes", nargs="+", choices=SHAPES, default=list(SHAPES))
    parser.add_argument("--blocks", type=int, default=10)
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    tools, generators = {}, {}
    for arm, (tree, tool) in (("before", args.before), ("after", args.after)):
        tools[arm] = tool.absolute()
        generators[arm] = runpy.run_path(str(tree / GENERATOR))["edits"]
    rng = random.Random(args.seed)
    args.out.mkdir(parents=True, exist_ok=True)
    observations = defaultdict(list)
    with (args.out / "samples.jsonl").open("w") as raw:
        for shape in args.shapes:
            clients = args.out / "clients" / shape
            for arm, generate in generators.items():
                (clients / arm).mkdir(parents=True, exist_ok=True)
                # With no tools the study writes only this revision's manifest and source.
                generate(clients / arm, shape, SHAPES[shape], 0, {})
            for i, order in enumerate(orders(tools, args.blocks, rng)):
                with tempfile.TemporaryDirectory() as temp:
                    for row in block(Path(temp), shape, SHAPES[shape], tools, clients, order):
                        print(json.dumps(dict(block=i, **row)), file=raw, flush=True)
                        observations[shape, row["step"]].append(row["samples"])
    rows = report(observations)
    result = dict(host=host(None), blocks=args.blocks, seed=args.seed, comparisons=rows)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print("## Native library builds\n")
    print("A ratio above 1 means the candidate took longer. Times are medians in seconds.\n")
    print("| Shape | Step | Clock | Before (s) | After (s) | Paired ratio | 95% interval |")
    print("| --- | --- | --- | ---: | ---: | ---: | --- |")
    for row in rows:
        interval = "–".join(f"{x:.3f}" for x in row["interval95"] or [])
        clock = "CPU" if row["clock"] == "cpu_seconds" else "Wall"
        print(f"| {row['shape']} {row['size']} | {row['step'].replace('_', ' ')} | {clock} | "
              f"{row['before']:.4f} | {row['after']:.4f} | {row['ratio']:.3f} | {interval} |")


if __name__ == "__main__":
    main()
