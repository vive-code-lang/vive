"""Time full UTF-8 iterator requests on the original physical inputs and link placements."""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import paired_clock
from benchmarks.studies.stdlib.utf8_iteration.prepare import REPO, clocks

with gzip.open(HERE / "elapsed.json.gz", "rt") as stream:
    ORIGINAL = json.load(stream)


def grade(family):
    record = ORIGINAL | {"table": [row | {"vive_ns": row["checked_ns"]} for row in ORIGINAL["table"]]}
    return paired_clock.validate(family, record)


def resolve(args, role, layout):
    directory = args.archived_products or clocks(REPO.resolve(), args.cache.resolve())
    return directory / ("checked" if role == "candidate" else role) / layout


if __name__ == "__main__":
    paired_clock.run(("iterator",), {"iterator": "ascii-index-reverse"}, grade, resolve,
                     "VIVE_UTF8_ITERATOR_CACHE", "benchmarks/utf8-iteration", comparisons=("historical",))
