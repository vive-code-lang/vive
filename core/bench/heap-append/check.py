"""Check append/refusal against two independently owned priority multisets."""
import argparse
from importlib import import_module
from itertools import product
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
probe = import_module("bench.deque-gap.check")


def expected(n, m, reserved, retry, deny):
    calls = 0
    def allocate():
        nonlocal calls
        current = calls
        calls += 1
        return current != deny

    caps = [n + m if reserved & 1 else n, n + m if reserved & 2 else m]
    for cap in caps:
        if cap and not allocate():
            return False, 0, calls, []

    heaps = [[], []]
    status = 7
    for side, size in enumerate((n, m)):
        for i in range(size):
            token = calls
            if not allocate():
                status = 37
                break
            heaps[side].append((token, 16, 2 * i + side))
        if status == 37:
            break

    if status == 7:
        grow = n and m and max(caps) < n + m
        if grow and not allocate():
            status = 11 if retry else 13
            if retry:
                assert allocate()
        if status != 13:
            heaps = [heaps[0] + heaps[1], []]
    h = (status * 33 + len(heaps[0])) * 33 + len(heaps[1])
    events = []
    for heap in heaps:
        for token, size, i in sorted(heap, key=lambda x: (x[2] & 3, x[2]), reverse=True):
            for word in (i & 3, i, i ^ 90):
                h = (h * 33 + word) & probe.MASK
            events.append((token, size, i))
    return True, h, calls, events


def cases():
    sizes = (0, 1, 2, 4, 8, 9, 17)
    for n, m, reserve, retry in product(sizes, sizes, range(4), range(2)):
        if n + m > 24:
            continue
        for deny in range(-1, n + m + 4):
            yield n, m, reserve, retry, deny


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        count, refs = probe.check(HERE / "custody.vive", "heap_append_trace", cases(),
                                  expected, args.sanitize, Path(temp))
    print(f"{count} append/resize/partial-construction custody histories and {refs} reference cases passed")
