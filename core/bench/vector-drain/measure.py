"""Measure complete public Vec drain lifecycles against stock Rust."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


@cache
def model(n, mode):
    vec = [(i * 2654435761 + 97) & MASK for i in range(n)]
    h = (7 * 33 + n) & MASK
    if n:
        h = (h * 33 + vec[-1]) & MASK
    if mode:
        first, end = ((0, 0), (0, n), (n // 2, n), (n // 4, n - n // 4),
                      (n // 2, min(n, n // 2 + 1)), (0, n // 4),
                      (n // 4, n - n // 4), (n // 2, n // 2), (0, n // 2),
                      (n // 4, n - n // 4), (n // 4, n - n // 4), (n // 4, n - n // 4))[mode]
        lo, hi = first, end
        for step in range(end - first + 1):
            h = (h * 33 + hi - lo) & MASK
            if hi == lo or mode in (5, 11) or (mode in (6, 10) and step == 1):
                break
            if mode == 6 or (mode not in (1, 9, 10) and step % 2):
                hi -= 1
                item = vec[hi]
            else:
                item = vec[lo]
                lo += 1
            h = (h * 33 + item) & MASK
        del vec[first:end]
    h = (h * 33 + len(vec)) & MASK
    for item in reversed(vec):
        h = (h * 33 + item) & MASK
    return h, n


if __name__ == "__main__":
    compare(HERE, {"drain_word": False, "drain_owner": True}, range(12), model, "drain", 985413, __doc__)
