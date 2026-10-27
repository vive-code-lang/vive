"""Measure ordered-set relation queries, paired with the same build and drop."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind, n, mode):
    scenario = mode // 2
    size = (n + 31) // 32 if scenario in (3, 4) else n
    a = {(4 * n if scenario == 4 else 0) + i * (64 if scenario in (3, 4) else 2) for i in range(size)}
    base = 1 if scenario == 1 else 2 * n if scenario == 2 else 0
    b = {base + 2 * i for i in range(n)}
    h = 7 + len(a) + len(b)
    if mode % 2:
        if scenario == 5:
            for _ in range(128):
                for s in (a, b):
                    h = (h * 33 + bool(s)) & MASK
                    if s:
                        for k in (min(s), max(s)):
                            h = (h * 33 + k) & MASK
        else:
            yes = a <= b if scenario in (0, 3) else a.isdisjoint(b)
            for _ in range(8):
                h = (h * 33 + yes) & MASK
    return h


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, ('set_relations',), digest, lambda kind, n: None, modes=range(12))
