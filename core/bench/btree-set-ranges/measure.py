"""Compare full BTreeSet construction, double-ended range visits, and drop with Rust and C++."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind, n, mode):
    h = 7 + n
    if mode == 0:
        return h
    if mode < 4:
        width = 1 if mode == 1 else 16
        starts = [(i * 4093 + 17) & (n - 1) for i in range(0, n, 16)]
        intervals = [(lo, min(n, lo + width)) for lo in starts]
    else:
        intervals = [(0, n)] * (1 if mode == 4 else 16)
    for lo, hi in intervals:
        from_back = False
        while lo < hi:
            if from_back:
                hi -= 1
                key = hi
            else:
                key = lo
                lo += 1
            h = (h * 33 + key) & MASK
            if mode >= 3:
                from_back = not from_back
    return h


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, ('set_ranges',), digest, lambda kind, n: None, modes=range(6))
