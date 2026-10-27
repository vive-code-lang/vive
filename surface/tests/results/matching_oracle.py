"""Independent matched-result expectations, frozen before compiler support."""
INPUTS = [*range(13), 2**32 - 1, 2**32, 2**64 - 1]
ENTRIES = ('route', 'recover', 'remap', 'increment', 'else_trap', 'ok_trap',
           'fallthrough', 'nested', 'looped', 'bool_match', 'discard', 'scalarwrap',
           'arg_trap', 'callee_trap', 'constant')
TRAP = {'status': 'trap'}


def returned(tag, value):
    return {'status': 'returned', 'words': [tag, value]}


def expected(entry, inputs):
    if entry == 'constant':
        return returned(1, 20)
    n, = inputs
    if not 0 <= n <= (1 if entry == 'bool_match' else 10):
        return TRAP
    if entry == 'route':
        return returned(1, 20) if n == 0 else returned(0, n)
    if entry in ('arg_trap', 'callee_trap'):
        return returned(0, n + 1) if n < 10 else TRAP
    if entry in ('recover', 'scalarwrap'):
        return returned(0, 3 if n == 0 else n)
    if entry == 'remap':
        return returned(1, 21) if n == 0 else returned(0, n)
    if entry == 'increment':
        return returned(1, 20) if n == 0 else returned(0, n + 1) if n < 10 else TRAP
    if entry == 'else_trap':
        return TRAP if n == 0 else returned(0, n)
    if entry == 'ok_trap':
        return returned(1, 20) if n == 0 else TRAP
    if entry == 'fallthrough':
        return returned(0, 8 if n == 0 else n + 1) if n < 10 else TRAP
    if entry == 'nested':
        return returned(1, 20 + n) if n <= 1 else returned(0, n - 1)
    if entry == 'looped':
        return returned(0, min(n, 3))
    if entry == 'bool_match':
        return returned(0, 2) if n else returned(1, 20)
    if entry == 'discard':
        return returned(0, 7 if n == 0 else 5)
    raise ValueError(entry)


def corpus():
    return [{'entry': entry, 'inputs': inputs, 'expected': expected(entry, inputs)}
            for entry in ENTRIES for inputs in ([[]] if entry == 'constant' else [[n] for n in INPUTS])]


def scalar_corpus():
    return [{'inputs': [n], 'expected': {'status': 'ok', 'value': 3 if n == 0 else n}
             if n <= 10 else TRAP} for n in INPUTS]


KNOWN = [
    ('recover', [0], returned(0, 3)), ('remap', [0], returned(1, 21)),
    ('increment', [10], TRAP), ('else_trap', [0], TRAP), ('else_trap', [10], returned(0, 10)),
    ('ok_trap', [0], returned(1, 20)), ('ok_trap', [1], TRAP),
    ('fallthrough', [0], returned(0, 8)), ('fallthrough', [10], TRAP),
    ('nested', [0], returned(1, 20)), ('nested', [1], returned(1, 21)),
    ('nested', [2], returned(0, 1)), ('looped', [10], returned(0, 3)),
    ('bool_match', [0], returned(1, 20)), ('bool_match', [1], returned(0, 2)),
    ('bool_match', [2], TRAP), ('discard', [0], returned(0, 7)),
    ('scalarwrap', [10], returned(0, 10)), ('constant', [], returned(1, 20)),
    ('arg_trap', [0], returned(0, 1)), ('arg_trap', [10], TRAP),
    ('callee_trap', [9], returned(0, 10)), ('callee_trap', [10], TRAP),
]
