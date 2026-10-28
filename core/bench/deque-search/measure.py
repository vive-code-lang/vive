"""Measure sorted ring queries with separate contiguous and wrapped construction controls."""
from bisect import bisect_left, bisect_right
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


@cache
def model(n, mode):
    data = [2 * (i // 4) for i in range(n)]
    keys = [x + (i & 1) for i, x in enumerate(data)] if 2 <= mode < 6 else []
    h = 7
    if mode >= 2:
        for i in range(n):
            index = i if mode < 4 else (i * 2654435761 + 109) & (n - 1)
            key = (keys if mode < 6 else data)[index]
            pos = (bisect_right if i % 3 == 1 else bisect_left)(data, key)
            hit = i % 3 == 2 and pos < n and data[pos] == key
            h = ((h * 33 + pos) * 33 + hit) & MASK
    for key in reversed(keys):
        h = (h * 33 + key) & MASK
    for value in data:
        h = (h * 33 + value) & MASK
    return h, n + len(keys)


if __name__ == "__main__":
    compare(HERE, {"search_word": False, "search_owner": True}, range(8), model,
            "search", 807113, __doc__, storage_counts=lambda n, mode, _arm: (1 + (2 <= mode < 6), 0))
