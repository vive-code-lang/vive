"""Measure wrapped suffix removal, clear and refill with public Vive and Rust deques."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


@cache
def model(n, mode):
    tag = lambda i: (i*2654435761 + 97) & MASK
    front = 0 if mode in (0, 2) else n//4
    ring = [tag(i) for i in range(n)]
    ring[:front] = reversed(ring[:front])
    if mode in (2, 3, 5):
        del ring[n//2:]
    elif mode in (4, 6):
        ring.clear()
    h = 7*33 + len(ring)
    extra = n - n//2 if mode == 5 else n if mode == 6 else 0
    ring.extend(tag(n+i) for i in range(extra))
    for value in ring:
        h = (h*33 + value) & MASK
    return h, n + extra


if __name__ == "__main__":
    compare(HERE, {"suffix_word": False, "suffix_owner": True}, range(8), model,
            "suffix", 807319, __doc__, storage_counts=lambda n, mode: (1, 0))
