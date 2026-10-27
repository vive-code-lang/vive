"""Literal/state-table outcomes frozen before structured-outcome implementation.

No compiler import, parser, emitted source or host cleanup action. Pure selection
models the already accepted combination policy; custody/event checks are separate.
"""
from itertools import product
VALUES = (0, 1, 7, 41, 53, 63)
TRAP = {'status': 'trap'}
WIDTHS = {'combine': 3, 'relay': 3, 'forward': 3, 'inspect': 2,
          'signal': 3, 'cleared': 3, 'snapshot': 3, 'toggle': 1}


def returned(*words):
    return {'status': 'returned', 'words': list(words)}


def expected(entry, inputs):
    if entry in ('combine', 'relay', 'forward', 'inspect'):
        flags, primary, secondary = inputs
        if not (0 <= flags <= 3 and 0 <= primary <= 63 and 0 <= secondary <= 63):
            return TRAP
        # Explicit four-way outcome table, with padding distinct from meaning.
        values = ((0, primary, 0), (1, primary, 0),
                  (2, secondary, 0), (3, primary, secondary))
        if entry == 'inspect':
            return returned(0, primary) if flags == 0 else returned(1, primary if flags == 1 else secondary)
        return returned(*values[flags])
    n, = inputs
    if entry == 'toggle':
        return returned(n) if n in (0, 1) else TRAP
    if not 0 <= n <= 63:
        return TRAP
    if entry == 'cleared':
        return returned(0, 0, 0)
    if entry in ('signal', 'snapshot'):
        return returned(0, 0, 0) if n == 0 else returned(1, n, 0)
    raise ValueError(entry)


def corpus():
    cases = []
    for entry in WIDTHS:
        inputs = (list(product(range(4), VALUES, VALUES)) +
                  [(4, 0, 0), (0, 64, 0), (1, 0, 64), (3, 2**64 - 1, 0)]) \
                 if entry in ('combine', 'relay', 'forward', 'inspect') else \
                 [(n,) for n in (*VALUES, 64, 2**64 - 1)]
        cases += [{'entry': entry, 'inputs': list(args), 'expected': expected(entry, args)} for args in inputs]
    return cases


KNOWN = [
    ('combine', [0, 7, 53], returned(0, 7, 0)),
    ('combine', [1, 41, 53], returned(1, 41, 0)),
    ('combine', [2, 41, 53], returned(2, 53, 0)),
    ('combine', [3, 41, 53], returned(3, 41, 53)),
    ('combine', [3, 0, 0], returned(3, 0, 0)),
    ('combine', [1, 0, 0], returned(1, 0, 0)),
    ('combine', [2, 0, 0], returned(2, 0, 0)),
    ('relay', [3, 41, 53], returned(3, 41, 53)),
    ('forward', [3, 0, 53], returned(3, 0, 53)),
    ('inspect', [3, 41, 53], returned(1, 53)),
    ('snapshot', [63], returned(1, 63, 0)),
    ('cleared', [63], returned(0, 0, 0)),
    ('toggle', [0], returned(0)), ('toggle', [1], returned(1)),
    ('toggle', [7], TRAP), ('combine', [1, 0, 64], TRAP),
]
