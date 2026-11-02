"""Recompute per-lifecycle time, paired ratios and allocator counts from retained native runs."""
import argparse
from collections import defaultdict
import csv
import io
import json
from pathlib import Path
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[5]
PLACEMENT = "891a340f1:core/bench/heap-append/placement/"
STUDIES = {
    "heap-placement": (PLACEMENT + "timings.tsv", "vive"),
    "heap-trim": (PLACEMENT + "trim/timings.tsv", "vive"),
    "heap-priority": ("891a340f1:core/bench/heap-append/priority-results/timings.tsv", "vive"),
    "deque-occupancy": ("core/bench/deque-gap/occupancy/qualified/timings.tsv", "checked"),
    "run-occupancy": ("core/bench/deque-gap/occupancy/run-metadata/timings.tsv", "checked"),
}


def table(source):
    if ":" in source:
        text = subprocess.check_output(["git", "-C", ROOT, "show", source], text=True)
    else:
        text = (ROOT / source).read_text()
    return csv.DictReader(io.StringIO(text), delimiter="\t")


def regrade(source, control):
    cells = defaultdict(lambda: defaultdict(dict))
    rows = 0
    for row in table(source):
        kind = row.get("case", "wrap_words")
        key = kind, int(row["n"]), int(row["mode"]), row.get("cohort", "")
        arm = row.get("app") or row["arm"]
        cells[key][int(row["block"])][arm] = int(row["elapsed_ns"]), int(row["repeats"]), int(row["digest"])
        rows += 1
    results = []
    for (kind, n, mode, cohort), blocks in sorted(cells.items()):
        samples = list(blocks.values())
        arms = sorted(samples[0])
        reference = control if control in arms else "bounds_store"
        for block in samples:
            if sorted(block) != arms or len({(count, digest) for _, count, digest in block.values()}) != 1:
                raise ValueError(f"{kind}, n={n}, mode={mode} has unmatched arms, counts or digests")
        times = {a: statistics.median(b[a][0] / b[a][1] for b in samples) for a in arms}
        ratios = {a: statistics.median(b[a][0] / b[reference][0] for b in samples) for a in arms if a != reference}
        results.append(dict(case=kind, n=n, mode=mode, cohort=cohort, blocks=len(blocks),
                            ns_per_lifecycle=times, reference=reference, paired_over_reference=ratios))
    return dict(source="archived native observations", receipt=source, samples=rows, cases=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=STUDIES)
    args = parser.parse_args()
    result = regrade(*STUDIES[args.study])
    if args.study == "heap-placement":
        result["allocation_traces"] = [
            {**{k: int(v) for k, v in row.items() if k not in ("case", "arm")}, "case": row["case"], "arm": row["arm"]}
            for row in table(PLACEMENT + "allocator/allocations.tsv")
        ]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
