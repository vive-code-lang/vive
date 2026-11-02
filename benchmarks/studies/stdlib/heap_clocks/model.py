"""Independent whole-lifecycle results for the recorded BinaryHeap clients."""
from functools import cache

MASK = (1 << 64) - 1
SHAPES = ("ascending", "descending", "mixed", "repeated")
LAYOUTS = ("clock-first", "kernel-first")


def key(index, shape):
    value = (index * 2654435761 + 97) & MASK
    if shape == "descending":
        return -value & MASK
    if shape == "mixed":
        return value * 11400714819323198485 & MASK
    if shape == "repeated":
        return value & 31
    return value


@cache
def digest(kind, n, mode):
    if kind.startswith("drain_"):
        if mode == 0:
            return 33 * 7 + n
        low, high, result = 1, n, 7
        visits = {4: 0, 5: min(n, 16), 6: n // 2}.get(mode, n)
        for i in range(visits):
            if mode == 2 or mode != 1 and i % 2:
                value, low = low, low + 1
            else:
                value, high = high, high - 1
            result = (33 * result + value) & MASK
        return (33 * result + (n // 2 if mode == 7 else 0)) & MASK

    shape = kind.split("_", 2)[2] if kind.count("_") == 2 else "ascending"
    initial = n // 2 if mode in (4, 5) else 0 if mode == 7 else n
    values = [key(i, shape) for i in range(initial)]
    result = 7
    if mode in (1, 7):
        result = (33 * result + sum(values)) & MASK
    if mode in (2, 3):
        values.clear()
    result = (33 * result + len(values)) & MASK
    extra = n if mode in (3, 7) else n - initial if mode in (4, 5) else 0
    values.extend(key(i, shape) for i in range(initial, initial + extra))
    for value in sorted(values, reverse=True):
        result = (33 * result + value) & MASK
    return result
