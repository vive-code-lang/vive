"""Bounded signed mathematical values over the existing unsigned word carrier."""
from .model import Token, fail

SIGN = 1 << 63
MIN = -SIGN
MAX = SIGN - 1
MASK = (1 << 64) - 1


def signed(checked, kind):
    return kind in checked.domains and checked.domains[kind][0] < 0


def word(value):
    return value & MASK


def validate(checked):
    """Admission facts, never an optimizer promise or an ABI signed-C type."""
    from .pattern_bindings import nodes
    active = any(low < 0 for low, _ in checked.domains.values())
    if active:
        token = next((f.token for f in checked.functions.values()), Token('', 1, 1))
        if (checked.library is not None or checked.records or checked.sums or checked.resources or
                checked.host_schemas or any(f.body is None or
                any(k.root().name != 'Bool' and k.root().name not in checked.domains for k in f.parameter_types) or
                f.result != 'Bool' and f.result not in checked.domains for f in checked.functions.values())):
            fail('S_UNSUPPORTED', 'signed domains currently require a pure scalar Source graph', token)
        for f in checked.functions.values():
            if any(n.kind == 'for' for n in nodes(f.body)):
                fail('S_UNSUPPORTED', 'signed-domain graphs exclude count iteration', f.token)
    for node in checked.nodes:
        kind = node.type.root().name
        if node.kind == 'int':
            lo, hi = (MIN, MAX) if signed(checked, kind) else (0, MASK)
            if not lo <= node.value <= hi:
                fail('S_CONSTANT' if signed(checked, kind) else 'S_UNSUPPORTED',
                     'operation literal exceeds its numeric carrier', node.token)
        if node.kind == 'neg' and not signed(checked, kind):
            fail('S_UNSUPPORTED', 'unary negation requires a negative-bearing domain', node.token)
        if node.kind == 'binary':
            operands = [child.type.root().name for child in node.children]
            if any(signed(checked, k) for k in operands) and node.value in ('&', '|', '^', '<<', '>>'):
                fail('S_UNSUPPORTED', 'signed operation requires a separate arithmetic contract', node.token)
        if node.kind == 'shift_count' and node.value < 0:
            fail('S_UNSUPPORTED', 'shift count cannot be negative', node.token)


def bias(emitter, value, token):
    target = emitter.slot()
    emitter.emit(f'xor {target} {value} {SIGN}', token)
    return target


def guard(emitter, value, bounds, token):
    low, high = bounds
    if (low, high) == (MIN, MAX):
        return
    biased = bias(emitter, value, token)
    if low != MIN:
        emitter.emit(f'le {word(low) ^ SIGN} {biased} else {emitter.trap}', token)
    if high != MAX:
        emitter.emit(f'le {biased} {word(high) ^ SIGN} else {emitter.trap}', token)


def arithmetic(emitter, operator, result, left, right, token):
    emitter.emit(f'{"add" if operator == "+" else "sub"} {result} {left} {right}', token)
    a, b = emitter.slot(), emitter.slot()
    emitter.emit(f'xor {a} {left} {result if operator == "+" else right}', token)
    emitter.emit(f'xor {b} {right if operator == "+" else left} {result}', token)
    emitter.emit(f'and {a} {a} {b}', token)
    emitter.emit(f'lt {a} {SIGN} else {emitter.trap}', token)


def product(emitter, result, left, right, token):
    # Correct the unsigned high product modulo the word carrier. The low word
    # fits signed transport exactly when the high word is its sign extension.
    high, sign, correction = emitter.slot(), emitter.slot(), emitter.slot()
    emitter.emit(f'mul {result} {left} {right}', token)
    emitter.emit(f'mulhi {high} {left} {right}', token)
    emitter.emit(f'sar {sign} {left} 63 64', token)
    emitter.emit(f'and {correction} {sign} {right}', token)
    emitter.emit(f'sub {high} {high} {correction}', token)
    emitter.emit(f'sar {sign} {right} 63 64', token)
    emitter.emit(f'and {correction} {sign} {left}', token)
    emitter.emit(f'sub {high} {high} {correction}', token)
    emitter.emit(f'sar {sign} {result} 63 64', token)
    emitter.emit(f'eq {high} {sign} else {emitter.trap}', token)


def constant_divmod(left, right):
    quotient = abs(left) // abs(right)
    if (left < 0) != (right < 0):
        quotient = -quotient
    return quotient, left - quotient * right


def division(emitter, operator, result, left, right, token):
    a_sign, b_sign, numerator, denominator = (emitter.slot() for _ in range(4))
    emitter.emit(f'sar {a_sign} {left} 63 64', token)
    emitter.emit(f'sar {b_sign} {right} 63 64', token)
    emitter.emit(f'xor {numerator} {left} {a_sign}', token)
    emitter.emit(f'sub {numerator} {numerator} {a_sign}', token)
    emitter.emit(f'xor {denominator} {right} {b_sign}', token)
    emitter.emit(f'sub {denominator} {denominator} {b_sign}', token)
    quotient, remainder = emitter.slot(), emitter.slot()
    emitter.temporary_words.update((quotient, remainder))
    emitter.emit(f'clear {quotient}', token)
    emitter.emit(f'clear {remainder}', token)
    emitter.emit(f'divmod {quotient} {remainder} {numerator} {denominator} else {emitter.trap}', token)
    emitter.emit(f'set {result} {quotient if operator == "/" else remainder}', token)
    # Both destinations are vacant before any later Source failure. In
    # particular an overflowing selected quotient must not leak live scratch.
    emitter.emit(f'clear {quotient}', token)
    emitter.emit(f'clear {remainder}', token)
    if operator == '/':
        sign, limit = emitter.slot(), emitter.slot()
        emitter.emit(f'xor {sign} {a_sign} {b_sign}', token)
        emitter.emit(f'or {limit} {sign} {MAX}', token)
        emitter.emit(f'le {result} {limit} else {emitter.trap}', token)
    else:
        sign = a_sign
    emitter.emit(f'xor {result} {result} {sign}', token)
    emitter.emit(f'sub {result} {result} {sign}', token)
