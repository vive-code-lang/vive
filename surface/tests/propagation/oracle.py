"""Behavior fixed before implementation; independent of parser/checker/emitter.

Inputs and expected outputs are ordinary values, not observations of generated
code. Error propagation returns from the containing function, never its caller.
"""
from itertools import product

ENTRIES = ('direct', 'after', 'snapshot', 'converted', 'conjunction',
           'disjunction', 'negation', 'looped', 'error_first', 'trap_first',
           'two_errors', 'recovered', 'typed')
INPUTS = [list(x) for x in product((0, 1), (0, 1, 30, 31), (0, 3, 7))]
INPUTS += [[2, 0, 0], [1, 32, 0], [0, 0, 8], [0, 2**64 - 1, 0]]
TRAP = {'status': 'trap'}


def returned(tag, value):
    return {'status': 'returned', 'words': [tag, value]}


def expected(entry, inputs):
    if entry == 'typed':
        return returned(1, 0)
    ok, n, error = inputs
    if ok not in (0, 1) or not 0 <= n <= 31 or not 0 <= error <= 7:
        return TRAP
    if entry == 'trap_first':
        return TRAP
    if entry in ('error_first', 'two_errors'):
        return returned(1, error)
    if entry == 'conjunction' and n == 0:
        return returned(0, 0)
    if entry == 'disjunction' and n > 0:
        return returned(0, 1)
    if not ok:
        return returned(0, error + 10) if entry == 'recovered' else returned(1, error)
    if entry in ('after', 'recovered'):
        return returned(0, n + 1) if n < 31 else TRAP
    if entry == 'looped':
        return returned(0, 3)
    if entry in ('converted', 'conjunction', 'disjunction'):
        return returned(0, int(n > 0))
    if entry == 'negation':
        return returned(0, int(n == 0))
    if entry in ('direct', 'snapshot'):
        return returned(0, n)
    raise ValueError(entry)


def corpus():
    return [{'entry': entry, 'inputs': values, 'expected': expected(entry, values)}
            for entry in ENTRIES for values in ([[]] if entry == 'typed' else INPUTS)]


def scalar_corpus():
    cases = []
    for values in INPUTS:
        result = expected('recovered', values)
        cases.append({'inputs': values, 'expected':
            {'status': 'ok', 'value': result['words'][1]} if result['status'] == 'returned' else TRAP})
    return cases
