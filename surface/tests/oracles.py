"""Independent expectations. Do not import compiler, parser, IR or lowering code.

Formulas model the stated fixture contracts, not the generated implementation.
Python integers retain exact intermediate values; fixture bounds are explicit.
"""
import random


def ok(value):
    return {'status': 'ok', 'value': value}


TRAP = {'status': 'trap'}


def input_refusal(entry, inputs, *, qualifier=''):
    """Distinguish invalid typed inputs from checked failures inside a worker."""
    name, lo, hi = {
        'sum_to': ('Count', 0, 20),
        'product': ('Wide', 0, 4294967295),
        'narrow': ('Total', 0, 210),
        'inferred_conversion': ('Total', 0, 210),
        'lower_bound': ('Positive', 10, 20),
    }.get(entry, ('Tiny', 0, 10))
    if any(x < lo or x > hi for x in inputs):
        return f'outside {qualifier}{name} ({lo}..={hi})'


def expected(entry, inputs):
    if entry == 'sum_to':
        n, = inputs
        return ok(n * (n + 1) // 2) if 0 <= n <= 20 else TRAP
    if entry == 'product':
        a, b = inputs
        value = a * b
        return ok(value) if 0 <= a <= 4294967295 and 0 <= b <= 4294967295 and value <= 4294967295 else TRAP
    if entry == 'boolean':
        a, b = inputs
        # Independent truth-table relation, rather than the source expression.
        return ok((a, b) != (True, False))
    if entry == 'inferred_bool':
        return ok(inputs == [False])
    if entry == 'difference':
        a, b = inputs
        return ok(a - b) if 0 <= b <= a <= 10 else TRAP
    n, = inputs
    if entry in ('narrow', 'inferred_conversion'):
        return ok(n) if 0 <= n <= 10 else TRAP
    if entry == 'lower_bound':
        return ok(n - 1) if 11 <= n <= 20 else TRAP
    if not 0 <= n <= 10:
        return TRAP
    if entry == 'intermediate':
        return ok(n) if n < 10 else TRAP
    if entry == 'branch':
        return ok(max(0, n - 1))
    if entry == 'short_and':
        return ok(n != 10)
    if entry == 'short_or':
        return ok(True)
    if entry == 'shadow':
        return ok(9 if n in (0, 1, 2, 3, 4) else n)
    if entry in ('compose', 'inferred_compose'):
        return ok(n + 2) if n <= 8 else TRAP
    if entry == 'inferred':
        return ok(n)
    if entry == 'control':
        return ok(min(n, 5))
    if entry == 'precedence':
        return ok(n + 6) if n <= 4 else TRAP
    if entry == 'associativity':
        return ok(n - 3) if n >= 3 else TRAP
    if entry == 'parentheses':
        return ok(3 * n) if n <= 3 else TRAP
    if entry == 'constant_conversion':
        return ok(n + 3) if n <= 7 else TRAP
    if entry == 'with_private_zero':
        return ok(n + 3) if n <= 7 else TRAP
    if entry == 'copied_arguments':
        return ok(n) if n <= 9 else TRAP
    if entry == 'evaluation_order':
        # At 10 the first argument traps; the divergent second argument must
        # never run. At other admitted inputs both calls terminate.
        return ok(n + 1) if n < 10 else TRAP
    raise ValueError(entry)


def corpus():
    cases = []
    def add(entry, inputs):
        cases.append({'id': f'{entry}-{len(cases):03}', 'entry': entry,
                      'inputs': inputs, 'expected': expected(entry, inputs)})
    for n in [*range(21), 21, 2**64-1]:
        add('sum_to', [n])
    for entry in ('intermediate', 'narrow', 'branch', 'short_and', 'short_or',
                  'shadow', 'compose', 'inferred', 'control', 'precedence',
                  'associativity', 'parentheses', 'evaluation_order', 'constant_conversion',
                  'inferred_compose', 'inferred_conversion', 'copied_arguments', 'with_private_zero'):
        for n in [*range(11), 11]:
            add(entry, [n])
    for a in range(11):
        for b in range(11):
            add('difference', [a, b])
    for n in (0, 9, 10, 11, 19, 20, 21):
        add('lower_bound', [n])
    for a in (False, True):
        add('inferred_bool', [a])
        for b in (False, True):
            add('boolean', [a, b])
    pairs = [(0, 4294967295), (1, 4294967295), (65535, 65535),
             (65536, 65536), (4294967295, 4294967295), (4294967296, 0)]
    rng = random.Random(7823)
    pairs += [(rng.randrange(100000), rng.randrange(100000)) for _ in range(12)]
    for a, b in pairs:
        add('product', [a, b])
    return cases


# Literal answers are a separate control on the general fixture formulas.
KNOWN = [
    ('sum_to', [0], {'status': 'ok', 'value': 0}),
    ('sum_to', [20], {'status': 'ok', 'value': 210}),
    ('sum_to', [21], {'status': 'trap'}),
    ('product', [65535, 65535], {'status': 'ok', 'value': 4294836225}),
    ('product', [65536, 65536], {'status': 'trap'}),
    ('intermediate', [10], {'status': 'trap'}),
    ('short_and', [10], {'status': 'ok', 'value': False}),
    ('short_or', [10], {'status': 'ok', 'value': True}),
    ('difference', [0, 1], {'status': 'trap'}),
    ('compose', [8], {'status': 'ok', 'value': 10}),
    ('compose', [9], {'status': 'trap'}),
    ('lower_bound', [10], {'status': 'trap'}),
    ('control', [10], {'status': 'ok', 'value': 5}),
    ('constant_conversion', [7], {'status': 'ok', 'value': 10}),
    ('constant_conversion', [8], {'status': 'trap'}),
    ('inferred_compose', [8], {'status': 'ok', 'value': 10}),
    ('inferred_compose', [9], {'status': 'trap'}),
    ('inferred_conversion', [11], {'status': 'trap'}),
    ('inferred_bool', [False], {'status': 'ok', 'value': True}),
    ('copied_arguments', [9], {'status': 'ok', 'value': 9}),
    ('copied_arguments', [10], {'status': 'trap'}),
    ('with_private_zero', [7], {'status': 'ok', 'value': 10}),
    ('with_private_zero', [8], {'status': 'trap'}),
]
