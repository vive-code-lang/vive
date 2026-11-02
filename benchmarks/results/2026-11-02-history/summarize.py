"""Rebuild the per-case timing table and paired comparison counts."""
import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import statistics
import sys


STUDY = Path(__file__).resolve().parent
sys.path.insert(0, str(STUDY.parents[2]))
from benchmarks.__main__ import read
from benchmarks.comparison import compare


HOSTS = ("m5", "xeon")
SEEDS = (20261102, 7112026)
BASELINES = ("before", "cpp", "rust")


def summarize(study, out, minimum_effect):
    catalog = read(study / "catalog.json.gz")
    reports = {(host, seed): read(study / "measurements" / f"stock-{host}-{seed}.json.gz")
               for host in HOSTS for seed in SEEDS}
    cases = catalog["cases"]
    groups = catalog["kernels"]
    out.mkdir(parents=True, exist_ok=True)
    overview = {"suite_revision": catalog["revision"], "kernels": len(groups), "cases": len(cases),
                "minimum_paired_effect": minimum_effect, "groups": {}, "cohorts": {}, "comparisons": {}}
    kernel_counts = Counter(groups.values())
    case_counts = Counter(groups[c["kernel"]] for c in cases.values())
    for group in sorted(kernel_counts):
        overview["groups"][group] = {"kernels": kernel_counts[group], "cases": case_counts[group]}

    fields = ["group", "kernel", "case", "shape", "host", "seed", "unit", "units_per_call",
              "calls_per_sample", "wall_ms", "before_ns", "after_ns", "cpp_ns", "rust_ns"]
    for baseline in BASELINES:
        fields.extend([f"after_over_{baseline}", f"{baseline}_lo95", f"{baseline}_hi95"])
    with gzip.open(out / "matrix.tsv.gz", "wt", newline="") as table:
        writer = csv.DictWriter(table, fieldnames=fields, delimiter="\t")
        writer.writeheader()
        for (host, seed), report in reports.items():
            results = report["results"]
            if (report["suite_revision"] != catalog["revision"] or report["workload_dirty"]
                    or report["failures"] or results.keys() != cases.keys()):
                raise ValueError(f"{host}/{seed} does not cover the frozen catalog")
            wall = [r["wall_ms"] for r in results.values()]
            slowest = max(results, key=lambda name: results[name]["wall_ms"])
            overview["cohorts"][f"{host}-{seed}"] = {
                "cpu": report["host"]["cpu"], "blocks": report["blocks"],
                "arm_observations": sum(len(s["order"]) for r in results.values() for s in r["samples"]),
                "sum_case_seconds": sum(wall) / 1000, "median_case_ms": statistics.median(wall),
                "p95_case_ms": statistics.quantiles(wall, n=20, method="inclusive")[-1],
                "max_case_ms": max(wall), "slowest_case": slowest,
            }
            for name, case in sorted(cases.items()):
                result = results[name]
                row = {"group": groups[case["kernel"]], "case": name, **case, "host": host, "seed": seed,
                       "unit": result["unit"], "units_per_call": result["units_per_call"],
                       "calls_per_sample": result["calls_per_sample"], "wall_ms": result["wall_ms"]}
                row.update({f"{arm}_ns": ns for arm, ns in result["ns_per_unit"].items()})
                for baseline, ratio in result["after_over"].items():
                    row[f"after_over_{baseline}"] = ratio["median"]
                    row[f"{baseline}_lo95"], row[f"{baseline}_hi95"] = ratio["interval95"]
                writer.writerow(row)

    with gzip.open(out / "paired.tsv.gz", "wt", newline="") as table:
        writer = csv.writer(table, delimiter="\t")
        writer.writerow(["group", "kernel", "case", "host", "baseline", "status",
                         "seed_a_ratio", "seed_a_lo95", "seed_a_hi95",
                         "seed_b_ratio", "seed_b_lo95", "seed_b_hi95"])
        for host in HOSTS:
            overview["comparisons"][host] = {}
            pair = [reports[host, seed] for seed in SEEDS]
            for baseline in BASELINES:
                rows = compare(pair, baseline, minimum_effect)
                overview["comparisons"][host][baseline] = dict(Counter(row["status"] for row in rows))
                for row in rows:
                    kernel = cases[row["case"]]["kernel"]
                    observations = [x for r in row["ratios"] for x in (r["median"], *r["interval95"])]
                    writer.writerow([groups[kernel], kernel, row["case"], host, baseline, row["status"],
                                     *observations])
    (out / "overview.json").write_text(json.dumps(overview, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", type=Path, default=STUDY)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--minimum-effect", type=float, default=0.05,
                        help="smallest relative change to classify across both seeds")
    args = parser.parse_args()
    summarize(args.study, args.out, args.minimum_effect)
