#!/usr/bin/env python3
"""Compare stable sort or ordered retention in the two original link placements."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.paired_clock import run
from benchmarks.studies.stdlib.stable_retain.history import FAMILIES, grade


REPRESENTATIVE = {
    "stable-fastpath": "word-ordered", "stable-ties": "held-reverse", "stable-merge": "word-nearly",
    "retain-advance": "set-keep", "retain-deferred": "map-half",
}


def products(args, role, layout):
    if args.archived_products:
        return args.archived_products / args.family / role / layout
    selected = "candidate" if args.comparison == "historical" else "after"
    source = selected if role in ("cpp", "rust") else role
    implementation = role if role in ("cpp", "rust") else "vive"
    return args.cache / "products" / args.family / source / implementation / layout


if __name__ == "__main__":
    run(FAMILIES, REPRESENTATIVE, grade, products, "VIVE_STABLE_RETAIN_CACHE", "stable-retain")
