"""Independent Result-local expectations; no compiler or generated source imports.

Frozen before lowering. Copies retain values, matches bind scalar snapshots,
ordinary error zero is distinct from success, and traps publish no outputs.
The deferred fixture is pure composition, not resource cleanup.
"""
INPUTS = [*range(13), 2**32 - 1, 2**32, 2**64 - 1]
ENTRIES = ('route', 'copied', 'reassigned', 'constructors', 'arm_snapshot',
           'repeated', 'shadowed', 'looped', 'deferred', 'bool_local',
           'arg_trap', 'callee_trap', 'selected_trap', 'scalarwrap', 'constant')
TRAP = {'status': 'trap'}


def returned(tag, payload):
    return {'status': 'returned', 'words': [tag, payload]}


def expected(entry, inputs):
    if entry == 'constant':
        return returned(1, 0)
    n, = inputs
    if not 0 <= n <= (1 if entry == 'bool_local' else 10):
        return TRAP
    if entry == 'bool_local':
        return returned(0 if n else 1, 0)
    if entry in ('arg_trap', 'callee_trap'):
        return returned(0, n + 1) if n < 10 else TRAP
    if entry == 'scalarwrap':
        return returned(0, n or 3)
    if entry == 'selected_trap':
        return returned(0, n or 3) if n <= 3 else TRAP
    if entry == 'deferred' and n == 2:
        return returned(1, 2)
    if entry == 'looped':
        return returned(0, min(n, 3)) if n else returned(1, 0)
    if entry in ENTRIES:
        return returned(0, n) if n else returned(1, 0)
    raise ValueError(entry)


def corpus():
    return [{'entry': entry, 'inputs': values, 'expected': expected(entry, values)}
            for entry in ENTRIES for values in ([[]] if entry == 'constant' else [[n] for n in INPUTS])]


def scalar_corpus():
    return [{'inputs': [n], 'expected': {'status': 'ok', 'value': n or 3} if n <= 10 else TRAP}
            for n in INPUTS]


KNOWN = [
    ('route', [0], returned(1, 0)), ('copied', [7], returned(0, 7)),
    ('copied', [0], returned(1, 0)), ('reassigned', [0], returned(1, 0)),
    ('constructors', [10], returned(0, 10)), ('arm_snapshot', [9], returned(0, 9)),
    ('arm_snapshot', [0], returned(1, 0)), ('repeated', [0], returned(1, 0)),
    ('shadowed', [7], returned(0, 7)), ('looped', [10], returned(0, 3)),
    ('looped', [0], returned(1, 0)), ('deferred', [0], returned(1, 0)),
    ('deferred', [2], returned(1, 2)), ('deferred', [8], returned(0, 8)),
    ('bool_local', [0], returned(1, 0)), ('bool_local', [1], returned(0, 0)),
    ('bool_local', [2], TRAP), ('arg_trap', [10], TRAP),
    ('callee_trap', [9], returned(0, 10)), ('selected_trap', [0], returned(0, 3)),
    ('selected_trap', [4], TRAP), ('constant', [], returned(1, 0)),
    ('route', [2**64 - 1], TRAP),
]
