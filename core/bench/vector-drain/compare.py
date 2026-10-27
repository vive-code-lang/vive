"""Compare two prebuilt Vec drain implementations with the same stock Rust executables."""
import argparse
from collections import defaultdict
import csv
from itertools import product
import json
from pathlib import Path
import shutil
from statistics import median, quantiles

from measure import model
from paired_lifecycle import LAYOUTS, SIZES, measure

def ratios(out, candidate):
    rows = {r["pid"]: r for r in map(json.loads, (out / "strategies-samples.jsonl").read_text().splitlines())}
    cells = defaultdict(list)
    for group in map(json.loads, (out / "strategies-groups.jsonl").read_text().splitlines()):
        if group["accepted"]:
            members = [rows[p] for p in group["pids"]]
            cells[tuple(group["case"])].append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in members})
    with (out / "strategies-ratios.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "layout", "arm", "relative_to", "blocks", "arm_ns", "other_ns",
                        "q25", "median", "q75"))
        for key, groups in sorted(cells.items()):
            for a, b in ((candidate, "eager"), ("eager", "rust"), (candidate, "rust")):
                quartiles = quantiles([t[a] / t[b] for t in groups], n=4, method="inclusive")
                table.writerow((*key, a, b, len(groups), round(median(t[a] for t in groups)),
                                round(median(t[b] for t in groups)), *(f"{v:.5f}" for v in quartiles)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("eager", "out"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--candidate", "--deferred", type=Path, required=True)
    parser.add_argument("--candidate-name", choices=("deferred", "first"), default="deferred")
    parser.add_argument("--extra", action="store_true", help="Compare the four additional range shapes")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    kinds = ("drain_word", "drain_owner")
    sources = {"eager": (args.eager, "vive"), args.candidate_name: (args.candidate, "vive"),
               "rust": (args.eager, "rust")}
    for kind, layout, arm in product(kinds, LAYOUTS, sources):
        directory, language = sources[arm]
        shutil.copy2(directory / f"{kind}-{language}-{layout}", out / f"{kind}-{arm}-{layout}")
    modes = range(8, 12) if args.extra else range(8)
    measure(out, args.cpu, list(product(kinds, SIZES, modes, LAYOUTS)),
            lambda kind, n, mode: model(n, mode)[0], args.target_ms,
            modes=dict.fromkeys(sources, 0), seed=237127, name="strategies")
    ratios(out, args.candidate_name)


if __name__ == "__main__":
    main()
