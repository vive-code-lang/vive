"""Independent library-call values fixed before compiler integration."""
from itertools import product

ENTRIES = ('direct', 'propagate', 'reused', 'ordered', 'unchanged', 'looped')
INPUTS = [*range(9), 2**32, 2**64 - 1]
TRAP = {'status': 'trap'}


def returned(tag, value):
    return {'status': 'returned', 'words': [tag, value]}


def expected(entry, inputs):
    if any(not 0 <= n <= 7 for n in inputs):
        return TRAP
    n = inputs[0]
    if entry in ('direct', 'propagate'):
        return {0: returned(1, 0), 1: returned(1, 3),
                4: returned(0, 2), 5: returned(0, 5)}.get(n, TRAP)
    if entry == 'reused':
        return returned(0, 0) if n else returned(1, 0)
    if entry == 'ordered':
        left, right = inputs
        return returned(0, left - right) if left >= right else returned(1, 0)
    if entry in ('unchanged', 'looped'):
        return returned(0, n)
    raise ValueError(entry)


def corpus():
    return [{'entry': entry, 'inputs': list(values), 'expected': expected(entry, values)}
            for entry in ENTRIES
            for values in (product(INPUTS, repeat=2) if entry == 'ordered' else [(n,) for n in INPUTS])]
