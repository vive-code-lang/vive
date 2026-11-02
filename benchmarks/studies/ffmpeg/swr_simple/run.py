#!/usr/bin/env python3
"""Time original SWR and padding commands with three sample-format paths in one ELF."""
import argparse
import csv
import gzip
import itertools
import json
import os
from pathlib import Path
from statistics import median, quantiles
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import INPUTS, build, options
sys.path.insert(0, str(INPUTS))
from commands import arguments, prepare, progress, timed
sys.path.insert(0, str(HERE.parent))
import sibling_ticks

ARMS = {"native": (15, 0), "prior": (0, 0), "simple": (0, 1)}
CASES = ("packed_pad", "planar_pad", "rate_convert", "extended_convert")
SIZES = (4099, 262147)


def select(arm, trace=False):
    mask, fill = ARMS[arm]
    os.environ.update(VIVE_SAMPLEFMT_STOCK_MASK=str(mask), VIVE_SAMPLEFMT_FILL=str(fill),
                      VIVE_SAMPLEFMT_TRACE=str(int(trace)))


def summarize(rows):
    result = []
    for frames, case in dict.fromkeys((int(r["frames"]), r["case"]) for r in rows):
        selected = [r for r in rows if int(r["frames"]) == frames and r["case"] == case]
        pairs = {}
        for r in selected:
            pairs.setdefault(int(r["pair"]), {})[r["arm"]] = int(r["wall_ns"])
        ratios = {}
        for a, b in (("prior", "native"), ("simple", "native"), ("simple", "prior")):
            values = [p[a] / p[b] for p in pairs.values()]
            quartiles = quantiles(values, n=4, method="inclusive")
            ratios[a + "/" + b] = {"median": median(values), "iqr": [quartiles[0], quartiles[2]]}
        result.append({"frames": frames, "case": case,
                       "median_ms": {a: median(p[a] for p in pairs.values()) / 1e6 for a in ARMS},
                       "paired_ratio": ratios})
    return result


def archived():
    with gzip.open(INPUTS / "original-samples.tsv.gz", "rt") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    with gzip.open(INPUTS / "original-time.json.gz", "rt") as f:
        original = json.load(f)
    if len({r["pid"] for r in rows}) != 288 or any(r["returncode"] != "0" for r in rows):
        raise ValueError("incomplete original SWR child records")
    cells = summarize(rows)
    if cells != original["summary"]:
        raise ValueError("the original paired medians or quartiles changed")
    return {"children": len(rows), "cells": cells, "arms": ARMS}


def prepare_jobs(products, directory, sizes, cases):
    checks, jobs = [], []
    for frames in sizes:
        expected = prepare(directory, frames)
        for case in cases:
            argv = arguments(directory / str(frames), frames, case)
            stock = subprocess.run([products["stock"], *argv], capture_output=True, check=True)
            if expected[case] is not None and stock.stdout != expected[case]:
                raise ValueError((frames, case, "stock PCM disagrees with independent samples"))
            complete = progress(stock.stderr)
            if complete[0] != len(stock.stdout):
                raise ValueError((frames, case, "stock progress length"))
            counts = {}
            for arm in ARMS:
                select(arm, trace=True)
                child = subprocess.run([products["image"], *argv], capture_output=True, check=True)
                lines = child.stderr.splitlines()
                ticks = [line.decode().split("\t") for line in lines if line.startswith(b"SAMPLEFMT\t")]
                counts[arm] = {name: int(count) for _, name, count in ticks}
                fields = b"\n".join(line for line in lines if not line.startswith(b"SAMPLEFMT\t"))
                if child.stdout != stock.stdout or progress(fields) != complete or len(counts[arm]) != 14:
                    raise ValueError((frames, case, arm, "complete checked PCM, progress or registered API counts"))
            checks.append({"frames": frames, "case": case, "output_bytes": complete[0], "output_us": complete[1],
                           "complete_PCM_equal": list(ARMS), "independent_sample_values": expected[case] is not None,
                           "registered_calls": counts, "argv": argv})
            jobs.append((frames, case, argv, complete))
    return checks, jobs


def run(args, directory):
    products = build(args)
    directory.mkdir(parents=True, exist_ok=True)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    sibling = sibling_ticks.sibling_of(cpu)
    sizes = args.frames or (SIZES if args.all else SIZES[:1])
    cases = args.case or CASES
    checks, jobs = prepare_jobs(products, directory, sizes, cases)
    rows = []
    orders = list(itertools.permutations(ARMS))
    rounds = args.rounds or (12 if args.all else 6)
    if not args.check_only:
        for group in range(rounds):
            for i in range(len(jobs)):
                op = (group + i) % len(jobs)
                frames, case, argv, expected = jobs[op]
                for pos, arm in enumerate(orders[(group + op) % len(orders)]):
                    select(arm)
                    seq = len(rows) + 1
                    before = sibling_ticks.sample(sibling)
                    obs = timed([products["image"], *argv], cpu, expected, directory / f"{seq:03d}.progress")
                    activity = sibling_ticks.delta(sibling, before, sibling_ticks.sample(sibling))
                    rows.append(dict(sequence=seq, pair=group, frames=frames, case=case, arm=arm,
                                     order=pos, **obs, **activity))
    return {"edition": args.compiler,
            "cpu": cpu, "sibling": sibling, "product": products, "checks": checks, "samples": rows,
            "cells": summarize(rows), "timing": "complete FFmpeg process to /dev/null with final progress bytes/time"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--case", action="append", choices=CASES)
    parser.add_argument("--frames", action="append", type=int, choices=SIZES)
    parser.add_argument("--all", action="store_true", help="both original sizes and all 12 paired rotations")
    parser.add_argument("--rounds", type=int, choices=range(2, 25))
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--archived-only", action="store_true", help="regrade all 288 original children")
    parser.add_argument("--records", type=Path, help="retain the fixtures and physical progress records")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.archived_only:
        result = archived()
        print(f"{result['children']} original children, {len(result['cells'])} three-arm cells")
    else:
        with tempfile.TemporaryDirectory(prefix="vive-swr-") as tmp:
            result = run(args, (args.records or Path(tmp)).resolve())
        print(f"{len(result['checks'])} complete output checks per arm, {len(result['samples'])} timed children")
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
