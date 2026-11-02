#!/usr/bin/env python3
"""Regrade the original paired clocks, compiler census and marked instruction observations."""
from collections import Counter, defaultdict
import gzip
import json
import statistics
import sys

from scoped_audio import HERE, ROOT

sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval


def paired_intervals(name, record):
    samples = defaultdict(list)
    for row in record["samples"]:
        samples[row["case"]].append(row["arms"])

    intervals = 0
    for case, summary in record["summary"].items():
        for comparison, value in summary.items():
            if comparison.count("/") != 2:
                continue
            numerator, denominator, event = comparison.split("/")
            ratios = [r[numerator][event] / r[denominator][event] for r in samples[case]]
            actual = [statistics.median(ratios), *median_interval(ratios)]
            expected = [value[k] for k in ("median", "lower", "upper")] if isinstance(value, dict) else value
            if actual != expected:
                raise ValueError(f"{name}/{case}/{comparison} differs from its original paired interval")
            intervals += 1
    return {
        "cases": len(samples), "blocks": len(record["samples"]),
        "intervals": intervals, "marked_instruction_records": len(record["counts"]),
    }


def compiler_census(name, registry, observations):
    entries = registry["entries"]
    admitted = sum(all(arm["exit"] == 0 for arm in entry["runs"]) for entry in entries)
    matched = sum(entry["same"] for entry in entries)
    if (len(entries), admitted, matched) != (registry["roots"], registry["admitted"], registry["matched"]):
        raise ValueError(f"{name} registry totals differ from the per-root records")

    counts = defaultdict(list)
    for observation in observations:
        counts[observation["root"], observation["role"]].append(observation)
    for (root, role), rows in counts.items():
        if len(rows) != 2 or rows[0]["emitted_c_bytes"] != rows[1]["emitted_c_bytes"]:
            raise ValueError(f"{name}/{root}/{role} has inconsistent export observations")
    ratios = []
    for root, role in counts:
        if role == "new":
            new = statistics.median(row["guest_instructions"] for row in counts[root, "new"])
            old = statistics.median(row["guest_instructions"] for row in counts[root, "old"])
            ratios.append(new / old)
    return {
        "roots": len(entries), "admitted": admitted, "equal_products_or_refusals": matched,
        "export_observations": len(observations), "instruction_ratio": [min(ratios), max(ratios)],
    }


def main():
    data = json.loads(gzip.decompress((HERE / "historical/events.json.gz").read_bytes()))
    for name in ("stream", "direct", "gray", "v3", "unselected-apps"):
        print(name, json.dumps(paired_intervals(name, data[name])))
    for name in ("affine", "select-store", "unselected"):
        print(name, json.dumps(compiler_census(name, data[name + "-registry"], data[name + "-issuer"])))
    qualifications = Counter(row["task"] for row in data["selected_qualifications"])
    print("selected output qualification", json.dumps(qualifications))


if __name__ == "__main__":
    main()
