"""Replay an original string append stage against Clang++ in both historical placements."""
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib import paired_clock
from benchmarks.studies.stdlib.vectors.append_history.prepare import SUBJECTS, build, history


def grade(family):
    return paired_clock.validate(family, history(family))


def resolve(args, role, layout):
    role = "vive" if role == "candidate" else role
    if args.archived_products:
        directory = history(args.family)["archived_directory"] if role == "vive" else "cpp-append-clock-products"
        return args.archived_products / directory / (role + "-" + layout)
    cache = args.cache.resolve()
    product = cache / (args.family + "-clock")
    if not (product / "build.json").is_file():
        build(Path(os.environ.get("VIVE_BENCH_REPO", ROOT)).resolve(), cache, args.family)
    return product / (role + "-" + layout)


def main():
    if len(sys.argv) == 1 or sys.argv[1].startswith("-"):
        sys.argv[1:1] = ["packed-parent"]
    paired_clock.run(tuple(SUBJECTS), dict.fromkeys(SUBJECTS, "unaligned-reserved"), grade, resolve,
                     "VIVE_OCTET_APPEND_CACHE", "benchmarks/octet-append-history", comparisons=("historical",))


if __name__ == "__main__":
    main()
