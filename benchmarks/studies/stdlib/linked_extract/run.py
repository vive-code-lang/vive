"""Replay the original prepared-list extraction clocks and inclusive instruction marks."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import paired_clock
from benchmarks.studies.stdlib.linked_extract.prepare import ISSUER, SOURCE, prepare, producer

CACHE = Path(os.environ.get("VIVE_LINKED_EXTRACT_CACHE", ROOT / ".research-cache/benchmarks/linked-extract"))


def grade(family):
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        original = json.load(stream)
    original["table"] = [row | {"vive_ns": row["extract_ns"]} for row in original["table"]]
    return paired_clock.validate(family, original)


def products(args):
    if args.archived_products:
        return args.archived_products.resolve()
    cache = args.cache.resolve()
    directory = cache / "linked-extraction"
    if not (directory / "profile.json").is_file():
        return prepare(Path(os.environ.get("VIVE_BENCH_REPO", ROOT)).resolve(), cache)
    return directory


def resolve(args, role, layout):
    return products(args) / ("extract" if role == "candidate" else role) / layout


def marks(argv):
    names = tuple(producer()["cases"])
    parser = argparse.ArgumentParser(description="Count guest instructions inside extract_work and check the complete result.")
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--archived-products", type=Path, help="root containing the four original role directories")
    parser.add_argument("--input", action="append", choices=names)
    parser.add_argument("--all", action="store_true", help="profile all seven original inputs")
    parser.add_argument("--out", type=Path, help="directory for the per-role Callgrind files, TSV and report")
    args = parser.parse_args(argv)
    selected = args.input or (names if args.all else ["short-mixed"])
    destination = args.out or args.cache / "profiles"
    rows = producer()["instructions"](products(args), destination, selected)
    table = ROOT / "core/bench/linked-extract/results/instructions.tsv"
    with table.open() as stream:
        original = {(r["case"], r["role"]): r for r in csv.DictReader(stream, delimiter="\t")}
    for row in rows:
        prior = original[row["case"], row["role"]]
        if any(str(row[field]) != prior[field] for field in ("size", "mask", "limit", "digest")):
            raise ValueError(f"changed original witness for {row['role']}/{row['case']}")
        row["original_Ir"] = int(prior["region_Ir"])
        row["delta_Ir"] = row["region_Ir"] - row["original_Ir"]
    result = {"source": SOURCE, "cursor_source": ISSUER, "issuer": ISSUER,
              "region": "Inclusive instructions in extract_work on the prepared list, clock-first placement.",
              "rows": rows, "equal_original": sum(row["delta_Ir"] == 0 for row in rows)}
    encoded = json.dumps(result, indent=2) + "\n"
    (destination / "report.json").write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    if sys.argv[1:2] == ["instructions"]:
        marks(sys.argv[2:])
    else:
        paired_clock.run(("clocks",), {"clocks": "short-mixed"}, grade, resolve,
                         "VIVE_LINKED_EXTRACT_CACHE", "benchmarks/linked-extract", comparisons=("historical",))
