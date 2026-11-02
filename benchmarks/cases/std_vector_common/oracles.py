"""Independent sequence models for the scalar collection fixture digests."""
from itertools import groupby

MASK = (1 << 64) - 1


def fold(start, values, multiplier=33):
    for value in values:
        start = (start * multiplier + value) & MASK
    return start


def pop(n, mode, seed, spare):
    values = list(range(seed, seed + n))
    digest = 7
    if values:
        values[-1] ^= 256
        if mode == 1 or (mode >= 2 and not values[-1] & 1):
            digest = fold(digest + 1, [values.pop()])
    return fold(digest, reversed(values))


def resize(n, capacity, target, seed):
    if target > MASK // 8:
        return None
    return fold(231 + max(0, target - n), reversed(range(seed, seed + target)))


def extract(n, first, end, action):
    if action >= 4:
        first, end = 0, n
    if not 0 <= first <= end <= n:
        return None
    removed, survivors = [], []
    visits = 0
    mode = action & 3
    for value in range(n):
        if first <= value < end and not (action == 3 and removed):
            value ^= 256
            visits += 1
            if mode and (mode != 2 or not value & 1):
                removed.append(value)
                continue
        survivors.append(value)
    return fold(fold(7, removed), [visits, *reversed(survivors)])


def dedup(n, shape, method, spare):
    ranks = [(i, 0, i // 4, i & 1, i * 256)[shape] for i in range(n)]
    keys = (lambda value: value & 255) if method else (lambda value: value)
    survivors = [next(run) for _, run in groupby(ranks, keys)]
    return fold(231 + max(0, n - 1) * (2 if method else 1), reversed(survivors))


def splice(n, first, end, added):
    if not 0 <= first <= end <= n:
        return None
    original = list(range(1, n + 1))
    replacement = range(4 * n, 4 * n + added)
    remaining = [*original[:first], *replacement, *original[end:]]
    return fold(fold(7, original[first:end]), reversed(remaining))


def flatten(width, n):
    count = width * n
    return fold(count * 2, (i * 5 + 11 for i in reversed(range(count))))


def linked(n, mask, limit):
    removed, remaining = [], []
    visits = 0
    for original in range(1, n + 1):
        value = original
        if len(removed) < limit:
            value += 256 + visits
            visits += 1
            if (mask >> (original & 7)) & 1:
                removed.append(value)
                continue
        remaining.append(value)
    digest = 0
    for value in [*removed, *remaining]:
        digest = ((digest * 33) ^ value) & MASK
    return digest
