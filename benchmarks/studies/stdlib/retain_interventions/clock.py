"""Pair the original prepared set clock with both shipping issuers and language controls."""
import os
import random

from benchmarks.studies.stdlib.paired_clock import execute
from .measure import digest


def compare(args, jobs):
    counts = sorted({shape.count for _, shape, _ in jobs})
    binaries = {metadata["arm"]: exe for exe, _, metadata in jobs}
    by_count = {shape.count: shape for _, shape, _ in jobs}
    original = {
        "config": {"labels": list(map(str, counts)),
                   "case_args": [list(map(int, by_count[count].arguments()[:-1])) for count in counts]},
        "digests": {str(i): digest(by_count[count]) for i, count in enumerate(counts)},
    }
    args.comparison = "shipping"
    offers = []
    for index in range(len(counts)):
        for role in binaries:
            if role == "after":
                continue
            other = "previous" if role == "before" else role
            for block in range(args.blocks):
                order = ("vive", other) if block % 2 else (other, "vive")
                offers.append(((other, None, index, "clock-first"), block, order, args.calls))
    random.Random(args.seed).shuffle(offers)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    return execute(args, original, (), lambda _, role, layout: binaries[role], jobs=offers)
