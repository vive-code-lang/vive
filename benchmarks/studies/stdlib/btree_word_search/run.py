"""Count the actual B-tree node visits and key probes in the original checked sweep."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import RESULTS, build, journal, options, variants


def historical_counts():
    cells = {}
    with (RESULTS / "counts.tsv").open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = (row["arm"], *(int(row[n]) for n in ("n", "mixed", "passes")))
            cells[key] = tuple(int(row[n]) for n in ("digest", "nodes", "comparisons"))
    original = {(r["arm"], *r["case"]): tuple(map(int, r["stdout"].split()))
                for r in journal() if r.get("stage") == "count" and r["status"] == 0}
    if original != cells:
        raise ValueError("original child observations disagree with the published table")
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--full", action="store_true", help="run all 36 original observations")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    products = build(args.repo.resolve(), args.cache.resolve(), args.lake, args.cc)
    original = historical_counts()
    cases = variants.CASES if args.full else [(64, 0, 8), (4096, 1, 8), (64, 0, 0)]
    rows = []
    for arm in variants.ARMS:
        for n, mixed, passes in cases:
            argv = [str(products / arm / "count"), *map(str, (n, mixed, passes))]
            result = tuple(map(int, subprocess.check_output(argv, text=True).split()))
            if result != original[arm, n, mixed, passes] or result[0] != variants.expected(n, mixed, passes):
                raise ValueError(f"counter or endpoint digest mismatch in {argv}: {result}")
            rows.append(dict(arm=arm, n=n, mixed=mixed, passes=passes, digest=result[0],
                             nodes=result[1], comparisons=result[2], argv=argv))
    report = dict(study="stdlib-btree-word-search-counters", original_cells=len(original),
                  cells=len(rows), policy_arms=list(variants.ARMS), rows=rows)
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(rows)} original node/comparison cells matched across {len(variants.ARMS)} policies")


if __name__ == "__main__":
    main()
