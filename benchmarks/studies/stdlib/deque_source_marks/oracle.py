"""Compute the final ordered digest without a Vive or VecDeque implementation."""
from functools import cache

MASK = (1 << 64) - 1


def fold(words, start=7):
    value = start
    for word in words:
        value = (33 * value + word) & MASK
    return value


def retention_cases(size):
    base = (size, size, size // 3)
    return [(*base, size, 0, 0), (*base, size, 1, 0), (*base, size, 2, 0),
            (*base, size // 4, 2, 0), (*base, size, 2, 1), (*base, size, 2, 2)]


@cache
def retained(capacity, size, front, limit, predicate, mode):
    indices = [*reversed(range(front)), *range(front, size)]
    visits = []
    survivors = []
    for pos, value in enumerate(indices):
        tag = value & 3
        if pos < limit:
            visits.append(tag)
            if mode:
                tag ^= 1
            if not (True, False, tag % 2 == 0, tag != 1)[predicate]:
                continue
        survivors.extend((value, tag))
    return fold([*visits, len(visits), len(survivors) // 2, *survivors], 11)


@cache
def walked(stage, args):
    if "rotation" in stage:
        _, size, front = args
        return fold([*range(front, 0, -1), *range(front + 1, size + 1)])
    size, wrapped, parameter, direction = args
    words = list(range(1, size + 1))
    if wrapped:
        words = [*reversed(words[1::2]), *words[::2]]
    if stage == "paired-cost":
        split = size // 2 if wrapped else size
        for start, stop in ((0, split), (split, size)):
            for i in range(0, stop - start, parameter):
                words[start + i] += i + 1
    else:
        left = size // 4 if parameter else 0
        right = size - left - 1
        for i in range(right - left + 1):
            if direction == 0 or direction == 2 and i % 2 == 0:
                pos = left
                left += 1
            else:
                pos = right
                right -= 1
            words[pos] += i + 1
    return fold(words)


def digest(stage, row):
    args = row["argv"]
    if row["scope"] == "marked":
        return walked(stage, tuple(map(int, args[1:])))
    return retained(*map(int, args))
