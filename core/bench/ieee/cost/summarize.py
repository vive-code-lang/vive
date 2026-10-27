"""Summarize same-block call times from the published CSV files."""
import csv
import json
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles

RESULTS = Path(__file__).resolve().parent / "results"


def summarize(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    cells = defaultdict(lambda: defaultdict(dict))
    warmups = 0
    for row in rows:
        block = int(row["block"])
        if block < 0:
            warmups += 1
            continue
        if "id" in row:
            case = "/".join(row[k] for k in ("width", "taps", "linear", "profile", "count"))
            calls = int(row["reps"])
        else:
            case = row["controls"] + "/" + row["variant"]
            calls = int(row["calls"])
        by_block = cells[case][row["arm"]]
        if block in by_block:
            raise ValueError((path.name, case, row["arm"], block))
        by_block[block] = int(row["elapsed_ns"]) / calls

    summary = {}
    for case, arms in sorted(cells.items()):
        for samples in arms.values():
            assert sorted(samples) == list(range(24))
        first = next(a for a in ("stock", "generic", "parent", "vive") if a in arms)
        ratios = {}
        for arm in sorted(arms.keys() - {first}):
            values = [arms[arm][i] / arms[first][i] for i in range(24)]
            q1, _, q3 = quantiles(values, method="inclusive")
            ratios[arm + "/" + first] = [median(values), q1, q3]
        summary[case] = dict(median_ns={a: median(v.values()) for a, v in arms.items()}, ratios=ratios)
    return dict(measured=len(rows) - warmups, warmup=warmups, cases=summary)


if __name__ == "__main__":
    print(json.dumps({p.name: summarize(p) for p in sorted(RESULTS.glob("*.csv"))}, indent=2))
