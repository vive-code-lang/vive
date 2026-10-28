"""Compare complete public vector iterator and drain lifecycles with Rust and C++."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = (1 << 64) - 1


@cache
def model(n, mode):
    items = [(i * 2654435761 + 97) & MASK for i in range(n)]
    h = 7

    def mix(value):
        nonlocal h
        h = (h * 33 + value) & MASK

    if mode:
        start, stop = {1: (0, n), 2: (0, n), 3: (0, n), 4: (n // 4, n - n // 4),
                       5: (0, n // 2), 6: (n // 2, n // 2)}[mode]
        lo, hi = start, stop
        for step in range(stop - start + 1):
            mix(hi - lo)
            if hi == lo:
                break
            if mode not in (1, 3):
                mix(items[lo])
                mix(items[hi - 1])
            if mode == 5 and step == 1:
                break
            if mode in (2, 4) and step % 2:
                hi -= 1
                mix(items[hi])
            else:
                mix(items[lo])
                lo += 1
        if mode in (1, 2):
            return h, n
        del items[start:stop]
    mix(len(items))
    for item in reversed(items):
        mix(item)
    return h, n


if __name__ == "__main__":
    compare(HERE, {"cursor_word": False, "cursor_owner": True}, range(7), model,
            "cursor", 349879, __doc__, cpp=HERE / "clock.cpp")
