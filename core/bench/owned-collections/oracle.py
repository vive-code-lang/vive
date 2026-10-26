"""Logical workloads using Python containers, independent of Vive's representations."""

from collections import deque

MASK = (1 << 64) - 1


def key(i):
    # Equal scalar tags can have different payloads, even with the same first word.
    return i >> 3, (i & 1, i >> 1 & 3)


def value(i, revision=0):
    return i + 1000 + revision, (i ^ (90 + revision), i + 17 + revision)


def observations(kind, n):
    if kind == "deque":
        data = deque(value(i) for i in range(n))
        for _ in range(n // 2):
            tag, payload = data.popleft()
            yield from (tag, *payload)
        for j in range(n):
            (data.appendleft if j % 2 == 0 else data.append)(value(n + j))
        for j in range(n):
            tag, payload = (data.pop if j % 2 == 0 else data.popleft)()
            yield from (tag, *payload)
        return
    if kind == "map":
        table = {key(i): value(i) for i in range(n)}
        table.update((key(i), value(i, 1)) for i in range(0, n, 2))
    else:
        table = {key(i) for i in range(n)}
        table.update(key(i) for i in range(0, n, 2))
    for i in range(n + 1):
        yield int(key(i) in table)
    for i in range(0, n, 2):
        if kind == "map":
            tag, payload = table.pop(key(i))
        else:
            stored = key(i)
            table.remove(stored)
            tag, payload = stored
        yield from (tag, *payload)


def digest(kind, n):
    result = 0
    for word in observations(kind, n):
        result = (33 * result + word) & MASK
    return result


def expected_payloads(kind, n):
    even = (n + 1) // 2
    if kind == "deque":
        return 2 * n
    if kind == "map":
        return 3 * n + 3 * even + 1
    return 2 * n + 2 * even + 1
