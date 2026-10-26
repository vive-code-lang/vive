"""Task expectations from formulas/tables; no compiler or candidate-source imports."""
from itertools import product

WORD_MAX = 2**64 - 1


def expected(task, values):
    if task == 'difference':
        a, b = values
        result = a - b if 0 <= b <= a <= 10 else None
    elif task == 'implication':
        a, b = values
        table = {(0, 0): 1, (0, 1): 1, (1, 0): 0, (1, 1): 1}
        result = table.get((a, b))
    else:
        n, = values
        if task == 'triangle':
            result = n * (n + 1) // 2 if 0 <= n <= 20 else None
        elif task == 'clamp':
            result = min(n, 10) if 0 <= n <= 2**32 - 1 else None
        elif task == 'tariff':
            result = 2 * min(n, 5) + 3 * max(n - 5, 0) if 0 <= n <= 20 else None
        elif task == 'compose':
            result = n + 2 if 0 <= n <= 8 else None
        else:
            raise ValueError(task)
    return {'status': 'trap'} if result is None else {'status': 'ok', 'value': result}


def inputs(task):
    if task == 'difference':
        return list(product(range(12), repeat=2))
    if task == 'implication':
        return list(product(range(3), repeat=2))
    if task in ('triangle', 'tariff'):
        return [(n,) for n in [*range(22), WORD_MAX]]
    if task == 'clamp':
        return [(n,) for n in [*range(12), 2**32 - 1, 2**32, WORD_MAX]]
    if task == 'compose':
        return [(n,) for n in [*range(12), WORD_MAX]]
    raise ValueError(task)


KNOWN = [
    ('triangle', [20], {'status': 'ok', 'value': 210}),
    ('triangle', [21], {'status': 'trap'}),
    ('difference', [0, 1], {'status': 'trap'}),
    ('difference', [10, 0], {'status': 'ok', 'value': 10}),
    ('clamp', [4294967295], {'status': 'ok', 'value': 10}),
    ('clamp', [4294967296], {'status': 'trap'}),
    ('implication', [1, 0], {'status': 'ok', 'value': 0}),
    ('implication', [2, 0], {'status': 'trap'}),
    ('tariff', [5], {'status': 'ok', 'value': 10}),
    ('tariff', [20], {'status': 'ok', 'value': 55}),
    ('compose', [8], {'status': 'ok', 'value': 10}),
    ('compose', [9], {'status': 'trap'}),
]
