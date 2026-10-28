"""Measure order-preserving indexed removal in a wrapped queue against Rust 1.88."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

KINDS = {"shift_word": False, "shift_owner": True}
MODES = range(6)


@cache
def model(n, mode):
    insert = bool(mode & 8)
    mode &= 7
    front = n // 4
    q = list(range(front, 0, -1)) + list(range(front + 1, n + 1))
    for i in range(min(n, 64) if mode else 0):
        side = {2: 0, 3: 1}.get(mode, i % 2)
        near = min(i % 8, n - 1)
        index = {1: (0, n - 1)[side], 2: near, 3: n-1-near,
                 4: n//2, 5: (4099*i+17) & (n-1)}[mode]
        if insert:
            item = q.pop(-1 if side else 0)
            q.insert(index, item)
        else:
            item = q.pop(index)
            if side:
                q.insert(0, item)
            else:
                q.append(item)
    h = 7
    for item in q:
        h = (33*h + item) % (1 << 64)
    return h, n


if __name__ == "__main__":
    compare(HERE, KINDS, MODES, model, "shift", 809117, __doc__)
