"""Compare complete owned B-tree entry lifecycles against Rust and C++."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


def hit_count(kind, n):
    width = 3 if kind == 'entry_hits' else 1
    return (n // 4) * width + min(n % 4, width)


@cache
def digest(kind, n, mode):
    rank = 109 % n if mode and n else 0
    order = []
    for _ in range(n):
        order.append(rank)
        rank = (rank + (2654435761 if mode else 1)) % n
    assert len(set(order)) == n
    entries = dict(zip(order, range(n)))
    observed = []
    width = 3 if kind == 'entry_hits' else 1
    for i, original in enumerate(order):
        key = original if i % 4 < width else original + n
        observed.append(key)
        if key in entries:
            observed.append(entries[key])
            entries[key] = n + i
    for key, value in sorted(entries.items()):
        observed.extend((key, value))
    h = 0
    for x in observed:
        h = ((h * 33 + x) * 33 + (x ^ 90)) & MASK
    return h


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, ('entry_hits', 'entry_misses'), digest,
                   lambda kind, n: 3 * n + hit_count(kind, n))
