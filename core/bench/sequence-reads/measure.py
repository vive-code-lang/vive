"""Compare shared deque indexing and bidirectional list reads over owned elements."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind, n, mode):
    split = n // 4
    values = [*range(split, n), *range(split)]
    observed = []
    if values:
        observed.extend((values[0], values[-1]))
    if kind == "deque_reads" and mode:
        pos = 109 % n if n else 0
        for _ in range(n):
            observed.append(values[pos])
            pos = (pos + 2654435761) % n
    else:
        observed.extend(reversed(values) if mode else values)
    h = n
    for x in observed:
        h = ((h * 33 + x) * 33 + (x ^ 90)) & MASK
    return h


if __name__ == "__main__":
    run_lifecycles(__doc__, HERE, ("deque_reads", "list_reads"), digest, lambda kind, n: n)
