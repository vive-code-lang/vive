"""Measure complete double-ended Vector iteration, early drop and recovery."""
from collections import deque
from functools import cache
from importlib import import_module
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.lifecycles import run_lifecycles
from bench.algorithms.measure import MASK
structural_hash = import_module("bench.derived-keys.check").digest


@cache
def digest(kind, n, mode):
    values = deque((i * 2654435761 + 109) & MASK for i in range(n))

    def observe(h, x):
        fields = (x,) if kind == "iter_words" else (2, x, x ^ 90)
        return (33 * h + structural_hash(fields)) & MASK

    h = 7
    for i in range(n // 4 if mode >= 3 else n):
        x = values.pop() if mode == 1 or (mode >= 2 and i & 1) else values.popleft()
        h = observe(h, x)
    h = (33 * h + len(values)) & MASK
    if mode == 4:
        while values:
            h = observe(h, values.pop())
    return h


if __name__ == "__main__":
    run_lifecycles(__doc__, HERE, ("iter_words", "iter_owners"), digest,
                   lambda k, n: n if k == "iter_owners" else 0, modes=range(5))
