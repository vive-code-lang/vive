"""Summarize paired planner measurements without combining distinct workloads."""

import argparse
import json
from pathlib import Path
import statistics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = json.loads(args.input.read_text())
    cells = []
    variants = ["rust-original", "rust-shortcircuit", "vive-host"]
    for workload, mode in sorted({(r["workload"], r["mode"]) for r in source["timings"]}):
        rows = [r for r in source["timings"] if (r["workload"], r["mode"]) == (workload, mode)]
        values = {
            name: {r["repeat"]: r["elapsed_ns"] / r["iterations"]
                   for r in rows if r["implementation"] == name}
            for name in variants
        }
        medians = {name: statistics.median(v.values()) for name, v in values.items()}
        comparisons = {}
        for control in variants[:2]:
            ratios = [values["vive-host"][k] / values[control][k]
                      for k in sorted(values["vive-host"])]
            comparisons[control] = {
                "median_of_paired_ratios": statistics.median(ratios),
                "range_of_paired_ratios": [min(ratios), max(ratios)],
                "ratio_of_separate_medians": medians["vive-host"] / medians[control],
            }
        cells.append({"workload": workload, "mode": mode,
                      "median_ns_per_plan": medians, "comparisons": comparisons})
    result = {
        "method": (
            "Each paired ratio uses Vive/control within the same repeat. Median of paired "
            "ratios is distinct from ratio of separate medians; both are explicitly named. "
            "Ranges are observed min/max, not confidence intervals. Values below 1 favor Vive."
        ),
        "scope": source["scope"],
        "repeats": source["repeats"],
        "all_shortcircuit_paired_ranges_cross_one": all(
            c["comparisons"]["rust-shortcircuit"]["range_of_paired_ratios"][0] < 1 <
            c["comparisons"]["rust-shortcircuit"]["range_of_paired_ratios"][1]
            for c in cells
        ),
        "cells": cells,
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
