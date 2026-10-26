"""Compare stable and swap vector edits on move-only, two-owner records."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind, n, mode):
    items = list(range(n))
    for i in range(min(n, 64)):
        source = (i * 2654435761 + 109) & (n - 1) if mode else 0
        if kind == 'ordered_edits':
            dest = (i * 2246822507 + 24690) & (n - 1) if mode else n - 1
            items.insert(dest, items.pop(source))
        else:
            items[source], items[-1] = items[-1], items[source]
    h = 0
    for value in reversed(items):
        high = value + 71
        for word in (value, value ^ 90, value ^ 165, high, high ^ 90):
            h = (h * 33 + word) & MASK
    return h


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, ('ordered_edits', 'swap_edits'), digest, lambda kind, n: 2 * n)
