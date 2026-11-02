"""Independent logical operations; no model of either Vive representation."""
from collections import deque
from functools import cache

MASK = (1 << 64) - 1
KINDS = ("words", "owners")
SIZES = (4096, 65536)
SMALL = (*range(10), 15, 16, 17, 255, 256, 257, 1023, 1024, 1025)


@cache
def expected(kind, n, mode):
    q, observed, released = deque(), [], []
    for i in range(n):
        (q.appendleft if mode == 5 and i % 2 else q.append)(i)
        pushed = i + 1
        count = (256 if mode == 1 and pushed % 256 == 0 else
                 1 if mode == 2 and pushed > 1024 else
                 n // 4 if mode == 3 and pushed == n // 2 else 0)
        for _ in range(count):
            item = q.popleft()
            observed.append(item)
            released.append(item)
    live_at_close = len(q) if mode == 3 else 0
    if mode == 3:
        while q:
            released.append(q.popleft())
    else:
        while q:
            item = q.pop() if mode in (4, 5) and len(observed) % 2 else q.popleft()
            observed.append(item)
            released.append(item)
    h = 0
    for item in observed:
        h = (h * 33 + item) & MASK
        if kind == "owners":
            h = (h * 33 + (item ^ 90)) & MASK
    return dict(digest=(h * 33 + len(observed)) & MASK,
                drops=released if kind == "owners" else [], live_at_close=live_at_close)


def cells():
    return [(kind, n, mode) for kind in KINDS for n in SIZES for mode in range(6)]
