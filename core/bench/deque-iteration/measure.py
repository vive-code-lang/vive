"""Measure full Deque consuming lifecycles on contiguous and wrapped rings."""
from collections import deque
from functools import cache
from importlib import import_module
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles
structural_hash = import_module("bench.derived-keys.check").digest


@cache
def digest(kind, n, mode):
    q = deque((i * 2654435761 + 109) & MASK for i in range(n))
    if mode:
        q.rotate(-(n // 4))

    def observe(h, x):
        fields = (x,) if kind == "ring_words" else (2, x, x ^ 90)
        return (33 * h + structural_hash(fields)) & MASK

    h = 7
    for i in range(n // 4 if mode >= 4 else n):
        back = mode == 3 or (mode != 2 and i & 1)
        h = observe(h, q.pop() if back else q.popleft())
    h = (33 * h + len(q)) & MASK
    if mode == 5:
        while q:
            h = observe(h, q.pop())
    return h


if __name__ == "__main__":
    run_lifecycles(__doc__, HERE, ("ring_words", "ring_owners"), digest,
                   lambda k, n: n if k == "ring_owners" else 0, modes=range(6))
