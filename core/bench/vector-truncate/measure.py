"""Compare complete word and owned Vec truncation lifecycles with Rust 1.88."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


@cache
def model(n, mode):
    rounds, boundary, refill = (
        (0, 0, n), (1, 0, 0), (1, n // 2, n), (4, 0, n),
        (4, max(0, n - 1), n), (4, MASK, n))[mode]
    vec = []
    h, created = 7, 0
    for epoch in range(rounds + 1):
        target = n if epoch == 0 else refill
        created += target - len(vec)
        vec.extend(((epoch * 65537 + i) * 2654435761 + 97) & MASK for i in range(len(vec), target))
        h = (h * 33 + len(vec)) & MASK
        if vec:
            h = (h * 33 + vec[-1]) & MASK
        if epoch < rounds:
            del vec[boundary:]
            h = (h * 33 + len(vec)) & MASK
    for item in reversed(vec):
        h = (h * 33 + item) & MASK
    return h, created


if __name__ == "__main__":
    compare(HERE, {"cut_word": False, "cut_owner": True}, range(6), model, "suffix", 189039, __doc__)
