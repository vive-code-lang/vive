"""Measure heap construction and sorted extraction on words and separately owned keys."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind, n, mode):
    keys = list(range(n))
    if mode == 3:
        keys = [((i * 2654435761 & MASK) >> 8) % 32 for i in keys]
    # The other modes permute the same ranks. The oracle uses only their
    # sorted multiset and deliberately does not implement heapify.
    keys.sort(reverse=True)
    if 'build' in kind:
        keys = keys[:16]
    h = 0
    for k in keys:
        h = (h * 33 + k) & MASK
        if 'owners' in kind:
            h = (h * 33 + (k ^ 90)) & MASK
    return h


if __name__ == '__main__':
    kinds = tuple(f'heap_{op}_{ty}' for op in ('build','sorted') for ty in ('words','owners'))
    run_lifecycles(__doc__, HERE, kinds, digest,
                   lambda kind, n: n if kind.endswith('owners') else 0, modes=range(4))
