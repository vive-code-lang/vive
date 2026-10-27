"""Frozen independent expectations; never imports the compiler or parses source."""
INPUTS = [*range(13), 2**32 - 1, 2**32, 2**64 - 1]
ENTRIES = ('route', 'chain', 'branch', 'looper', 'argument_trap', 'narrow',
           'bool_input', 'bool_error', 'constant_success', 'constant_error',
           'constant_trap', 'two_inputs')


def returned(tag, value):
    return {'status': 'returned', 'words': [tag, int(value)]}


def expected(entry, inputs):
    if entry == 'constant_success':
        return returned(0, 0)
    if entry == 'constant_error':
        return returned(1, 20)
    if entry == 'constant_trap':
        return {'status': 'trap'}
    if entry == 'two_inputs':
        a, b = inputs
        if not (0 <= a <= 10 and 0 <= b <= 10):
            return {'status': 'trap'}
        if a == 0:
            return returned(1, 21)
        return returned(0, a + b) if a + b <= 10 else {'status': 'trap'}
    n, = inputs
    if not 0 <= n <= (1 if entry == 'bool_input' else 10):
        return {'status': 'trap'}
    if entry in ('route', 'chain'):
        return returned(1, 20) if n == 0 else returned(0, n)
    if entry == 'branch':
        return returned(1, 20) if n == 0 else returned(0, n) if n < 5 else returned(1, 21)
    if entry == 'looper':
        return returned(0, 0 if n < 3 else 3)
    if entry == 'argument_trap':
        return returned(0, n + 1) if n < 10 else {'status': 'trap'}
    if entry == 'narrow':
        return returned(1, 21) if n == 0 else returned(0, n) if n <= 3 else {'status': 'trap'}
    if entry == 'bool_input':
        return returned(0, 0) if n else returned(1, 21)
    if entry == 'bool_error':
        return returned(0, 0) if n == 0 else returned(1, n < 5)
    raise ValueError('unknown entry: ' + entry)


def corpus():
    cases = []
    for entry in ENTRIES:
        if entry.startswith('constant_'):
            inputs = [[]]
        elif entry == 'two_inputs':
            inputs = [[a, b] for a in [0, 1, 5, 10, 11, 2**64 - 1]
                      for b in [0, 1, 5, 10, 11, 2**64 - 1]]
        else:
            inputs = [[n] for n in INPUTS]
        cases.extend({'entry': entry, 'inputs': value, 'expected': expected(entry, value)}
                     for value in inputs)
    return cases


KNOWN = [
    ('chain', [0], returned(1, 20)), ('chain', [10], returned(0, 10)),
    ('branch', [5], returned(1, 21)), ('looper', [2], returned(0, 0)),
    ('looper', [3], returned(0, 3)), ('argument_trap', [10], {'status': 'trap'}),
    ('narrow', [0], returned(1, 21)), ('narrow', [4], {'status': 'trap'}),
    ('bool_input', [1], returned(0, 0)), ('bool_input', [2], {'status': 'trap'}),
    ('bool_error', [5], returned(1, 0)), ('two_inputs', [1, 5], returned(0, 6)),
    ('two_inputs', [10, 1], {'status': 'trap'}),
    ('two_inputs', [0, 11], {'status': 'trap'}),
]
