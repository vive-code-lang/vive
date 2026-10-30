# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check the four-arm or same-provider blocks and summarize paired times."""
import argparse
from collections import Counter
import csv
import itertools
import math
import json
from pathlib import Path
from statistics import median, quantiles


def describe(values):
    ordered = sorted(values)
    q1, _, q3 = quantiles(ordered, n=4, method="inclusive")
    n = len(ordered)
    low = 0
    probability = 0.0
    while probability + math.comb(n, low) / 2**n <= 0.025:
        probability += math.comb(n, low) / 2**n
        low += 1
    low -= 1
    return {"median": median(ordered), "q1": q1, "q3": q3,
            "sign_interval": [ordered[low], ordered[n-1-low]], "faster": sum(v < 1 for v in ordered)}


def summarize(records, arms):
    total = 120 if len(arms) == 5 else 48
    assert len(records) == total * 2 * len(arms)
    orders = list(itertools.permutations(arms))
    results = {}
    for placement in ("one", "two"):
        blocks = [sorted((row for row in records if row["block"] == i and row["placement"] == placement),
                         key=lambda row: row["position"]) for i in range(total)]
        for first in range(0, total, len(orders)):
            group = blocks[first:first + len(orders)]
            assert Counter(tuple(r["arm"] for r in block) for block in group) == Counter(orders)
        for block in blocks:
            assert len({r["digest"] for r in block}) == 1 and all(r["calls"] == 128 for r in block)
        results[placement] = {}
        for clock in ("wall_ns", "cpu_ns"):
            times = {arm: [next(r[clock] / r["calls"] for r in block if r["arm"] == arm)
                           for block in blocks] for arm in arms}
            results[placement][clock] = {
                "median_microseconds": {arm: median(t) / 1000 for arm, t in times.items()},
                "paired_vive_over": {
                    arm: describe([v / c for v, c in zip(times["vive"], times[arm])])
                    for arm in arms if arm != "vive"
                },
            }
    return results


def read_records(path, cohort):
    if path.suffix == ".tsv":
        with path.open() as file:
            records = [row for row in csv.DictReader(file, delimiter="\t") if row["cohort"] == cohort]
        for row in records:
            for key in ("block", "position", "digest", "calls", "wall_ns", "cpu_ns"):
                row[key] = int(row[key])
        return records
    return [json.loads(line) for line in path.read_text().splitlines()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("--arms", choices=["languages", "provider", "all"], default="all")
    args = parser.parse_args()
    groups = {"provider": ("vive", "hand"), "languages": ("vive", "rust", "cpp", "thread"),
              "all": ("vive", "rust", "cpp", "thread", "hand")}
    arms = groups[args.arms]
    rows = read_records(args.rows, args.arms)
    args.result.write_text(json.dumps(summarize(rows, arms), indent=2) + "\n")


if __name__ == "__main__":
    main()
