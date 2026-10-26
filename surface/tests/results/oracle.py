"""Independent returned-value expectations. No compiler/source inspection."""

INPUTS = [*range(13), 2**32 - 1, 2**32, 2**64 - 1]
ENTRIES = ('route', 'narrow', 'narrow_error', 'bool_ok', 'bool_error',
           'helper', 'bool_input', 'looper', 'constant_success',
           'constant_error', 'constant_trap')


def returned(tag, payload):
    return {'status': 'returned', 'words': [tag, int(payload)]}


def expected(entry, inputs):
    if entry == 'constant_success':
        return returned(0, 0)
    if entry == 'constant_error':
        return returned(1, 20)
    if entry == 'constant_trap':
        return {'status': 'trap'}
    n, = inputs
    if n < 0 or n > (1 if entry == 'bool_input' else 10):
        return {'status': 'trap'}
    if entry == 'route':
        return returned(1, 20) if n == 0 else returned(0, n)
    if entry in ('narrow', 'narrow_error'):
        if n == 0:
            return returned(1, 21) if entry == 'narrow' else returned(0, 0)
        return returned(int(entry == 'narrow_error'), n) if n <= 3 else {'status': 'trap'}
    if entry == 'bool_ok':
        return returned(1, 20) if n == 0 else returned(0, n < 5)
    if entry == 'bool_error':
        return returned(0, 0) if n == 0 else returned(1, n < 5)
    if entry == 'helper':
        if n == 0:
            return returned(1, 21)
        return returned(0, n + 1) if n < 10 else {'status': 'trap'}
    if entry == 'bool_input':
        return returned(0, 0) if n else returned(1, 0)
    if entry == 'looper':
        return returned(0, n) if n < 3 else returned(1, 20)
    raise ValueError('unknown oracle entry: ' + entry)


def corpus():
    return [{'entry': entry, 'inputs': inputs, 'expected': expected(entry, inputs)}
            for entry in ENTRIES
            for inputs in ([[]] if entry.startswith('constant_') else [[n] for n in INPUTS])]


KNOWN = [
    ('route', [0], returned(1, 20)), ('route', [11], {'status': 'trap'}),
    ('narrow', [3], returned(0, 3)), ('narrow', [4], {'status': 'trap'}),
    ('narrow_error', [3], returned(1, 3)), ('narrow_error', [4], {'status': 'trap'}),
    ('bool_ok', [5], returned(0, 0)), ('bool_error', [5], returned(1, 0)),
    ('bool_input', [2], {'status': 'trap'}), ('helper', [10], {'status': 'trap'}),
    ('looper', [2], returned(0, 2)), ('looper', [3], returned(1, 20)),
]
