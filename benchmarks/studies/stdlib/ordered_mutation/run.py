"""Compare prepared mutable pair, value and bounded-range traversal in two linked placements."""
from pathlib import Path
import gzip
import json
import os
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import paired_clock
from benchmarks.studies.stdlib.ordered_mutation.prepare import prepare


def grade(family):
    with gzip.open(HERE / "original.json.gz", "rt") as source:
        return paired_clock.validate(family, json.load(source))


def resolve(args, role, layout):
    program = "vive" if role == "candidate" else role
    if args.archived_products:
        return args.archived_products / "mutate" / program / layout
    cache = args.cache.resolve()
    products = cache / "mutation"
    if not (products / "profile.json").is_file():
        prepare(Path(os.environ.get("VIVE_BENCH_REPO", ROOT)).resolve(), cache, os.environ.get("LAKE", "lake"))
    return products / program / layout


if __name__ == "__main__":
    paired_clock.run(("mutate",), {"mutate": "forward-range-4096-4097"}, grade, resolve,
                     "VIVE_ORDERED_MUTATION_CACHE", "benchmarks/ordered-mutation",
                     comparisons=("historical",))
