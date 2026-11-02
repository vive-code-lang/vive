"""Report program medians and source effects after excluding blocks with a busy sibling."""
import argparse
import gzip
import json
import math
from pathlib import Path
import random
from statistics import median


def read_rows(path, window=None):
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as stream:
        tape = json.load(stream)
    if window is not None:
        tape = tape["clocks"][window]
    if "clock" in tape:
        return tape["clock"]["rows"]
    return [dict(zip(tape["columns"], row, strict=True)) for row in tape["rows"]]


def inspect(rows, groups):
    cells = {}
    for row in rows:
        cells.setdefault(row["case"], {}).setdefault(row["block"], {})[row["arm"]] = row
    blocks = sorted({r["block"] for r in rows})
    arms = sorted({r["arm"] for r in rows})
    weight = {a: (1 if a in "ST" else -1) / (len(arms) / 2) for a in arms}
    rng = random.Random(7122)
    draws = [rng.choices(blocks, k=len(blocks)) for _ in range(4000)]
    medians, individual, per_case = {}, {}, {}
    for tag, by_block in cells.items():
        medians[tag] = {arm: round(median(r[arm]["wall_ns"] for r in by_block.values()) / 1e6, 3)
                        for arm in arms}
        ticks = {a: [r[a]["sibling_ticks"] for r in by_block.values()] for a in arms}
        if any(t is None for seq in ticks.values() for t in seq):
            raise ValueError("Sibling sensitivity requires samples taken with --cpu on an SMT pair")
        clean = {b: sum(weight[a] * math.log(obs[a]["wall_ns"]) for a in arms)
                 for b, obs in by_block.items() if all(obs[a]["sibling_ticks"] == 0 for a in arms)}
        point = sum(clean.values()) / len(clean) if clean else None
        samples = []
        for draw in draws:
            values = [clean[b] for b in draw if b in clean]
            samples.append(sum(values) / len(values) if values else None)
        per_case[tag] = point, samples
        individual[tag] = {"complete_zero_tick_sets": len(clean),
                           "effect_pct": round(100 * math.expm1(point), 3) if point is not None else None,
                           "ticks_and_intervals_by_arm": {a: [sum(ts), sum(t > 0 for t in ts)] for a, ts in ticks.items()}}
    result = {}
    for group, tags in groups.items():
        if not set(tags) <= cells.keys():
            continue
        points = [per_case[tag][0] for tag in tags]
        counts = [individual[tag]["complete_zero_tick_sets"] for tag in tags]
        center = round(100 * math.expm1(sum(points) / len(points)), 2) if None not in points else None
        accepted = sorted(100 * math.expm1(sum(row) / len(row))
                          for row in zip(*(per_case[tag][1] for tag in tags), strict=True) if None not in row)
        interval = [round(accepted[int(p * len(accepted))], 2) for p in (.025, .975)] if accepted else None
        result[group] = {"effect_pct": center, "interval_pct": interval, "per_case_clean_range": [min(counts), max(counts)]}
    return {"median_wall_ms": medians, "sibling_clean": {"individual": individual, "groups": result}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", type=Path, help="source experiment study.json")
    p.add_argument("samples", type=Path, help="original tape, normal clock report or compact published observations")
    p.add_argument("--window", help="named clock in compact published observations")
    args = p.parse_args()
    study = json.loads(args.study.read_text())
    print(json.dumps(inspect(read_rows(args.samples, args.window), study["groups"]), indent=2))


if __name__ == "__main__":
    main()
