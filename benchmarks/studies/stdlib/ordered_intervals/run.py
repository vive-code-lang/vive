#!/usr/bin/env python3
"""Run the original word/owner reversal or ordered split in both link orders."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.ordered_intervals.prepare import product_dir, read
from benchmarks.studies.stdlib.paired_clock import run, validate


def grade(family):
    return validate(family, read("originals")[family])


def products(args, role, layout):
    if args.archived_products:
        return args.archived_products / args.family / role / layout
    checked = "after" if args.comparison == "unification" else "candidate"
    source = checked if role in ("cpp", "rust") else role
    language = role if role in ("cpp", "rust") else "vive"
    return product_dir(args.cache, args.family, source) / language / layout


def frozen(original):
    config = original["config"]
    if config["baselines"] == ["rust", "cpp"]:
        # The earliest packed split had no previous checked actor. For the compiler
        # comparison, give the checked pair the same input and batch as the Rust pair.
        pairs = [(["previous", *key[1:]], *rest) for key, *rest in original["pairs"] if key[0] == "rust"]
        table = [row | {"other": "previous"} for row in original["table"] if row["other"] == "rust"]
        return original | {"pairs": original["pairs"] + pairs, "table": original["table"] + table,
                           "config": config | {"baselines": ["previous", "rust", "cpp"]}}
    if "rank" not in config["baselines"]:
        return original
    # The historical partition comparison used three checked algorithms and Rust.
    # The separate compiler comparison uses the unchanged native Clang++ split client.
    roles = {"rank": "previous", "packed": "cpp", "linear": "cpp", "rust": "rust"}
    pairs = [([roles[key[0]], *key[1:]], *rest) for key, *rest in original["pairs"]]
    table = [r | {"other": roles[r["other"]]} for r in original["table"]]
    return original | {"pairs": pairs, "table": table, "config": config | {"baselines": ["previous", "cpp", "rust"]}}


if __name__ == "__main__":
    cohorts = read("originals")
    defaults = {"reverse-words": "word-left", "reverse-width": "descriptor-left", "reverse-owners": "descriptor-left",
                "partition-dedicated": "map-4096-sorted-4of8", "partition-selected": "map-65536-sorted-4of8"}
    defaults.update({"partition-packed-original": "map-small-middle", "partition-rank-original": "map-small-middle",
                     "partition-linear-original": "map-small-middle", "reverse-words-original": "word-left"})
    run(tuple(cohorts), defaults, grade, products, "VIVE_ORDERED_INTERVAL_CACHE", "ordered-intervals", frozen)
