"""Time complete ordered Vec transfer and relative reservation lifecycles against stock Rust."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


@cache
def model(n, mode):
    items = [(i * 2654435761 + 97) & MASK for i in range(n)]
    if mode == 0:
        a, b = items[:n // 2], items[n // 2:]
    elif mode in (3, 4, 5):
        at = {3: n // 2, 4: 0, 5: n}[mode]
        a, b = items[:at], items[at:]
    else:
        a, b = items, []
    h = 7
    for group in (b, a):
        h = (h * 33 + len(group)) & MASK
        for tag in reversed(group):
            h = (h * 33 + tag) & MASK
    return h, n


def storage_counts(n, mode, _arm):
    if mode <= 4:
        return 2, int(mode == 2)
    if mode == 5:
        return 1, 0
    if mode == 6:
        return 1, (n - 1).bit_length() - 2
    return 1, 1


if __name__ == "__main__":
    compare(HERE, {"transfer_word": False, "transfer_owner": True}, range(9), model,
            "transfer", 2071043, __doc__, storage_counts=storage_counts)
