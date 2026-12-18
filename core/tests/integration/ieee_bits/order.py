"""Check classification, ordering and extrema including NaNs and signed zero."""
import ctypes as C
from itertools import product
import math
from pathlib import Path
import struct

from native import STD, export, library, run, word_op

OPS = ('eq', 'lt', 'le', 'min_number', 'max_number')


def order(lib, width, infinity, quiet):
    fns = [word_op(lib, f'f{width}_bits_{op}', 2) for op in OPS]
    sign = 1 << (width - 1)
    cases = [s | x for s in (0, sign) for x in (0, 1, infinity-1, infinity, infinity+1, quiet+3)]
    noise = 0xdeadbeef00000000 if width == 32 else 0
    out = C.c_uint64()

    ge = word_op(lib, 'f64_bits_ge', 2) if width == 64 else None
    key = word_op(lib, f'f{width}_bits_sort_key')
    restore = word_op(lib, f'f{width}_bits_from_sort_key')
    rank = getattr(lib, f'vive_rank{width}')
    lane = C.c_uint32 if width == 32 else C.c_uint64
    rank.argtypes, rank.restype = [lane, lane, C.POINTER(lane)], C.c_bool
    compare = getattr(lib, f'vive_f{width}_compare')
    results = [C.c_uint64() for _ in range(6)] + [lane(), lane()]
    compare.argtypes = [lane, lane] + [C.POINTER(type(v)) for v in results]
    compare.restype = C.c_bool
    not_less = getattr(lib, f'vive_f{width}_not_less')
    not_less.argtypes, not_less.restype = [lane, lane], C.c_bool
    not_le = getattr(lib, f'vive_f{width}_not_le')
    not_le.argtypes, not_le.restype = [lane, lane, C.POINTER(C.c_uint64)], C.c_bool
    finite = getattr(lib, f'vive_f{width}_finite_or_nan')
    finite.argtypes, finite.restype = [lane, C.POINTER(C.c_uint64)], C.c_bool
    zero = getattr(lib, f'vive_f{width}_is_zero')
    zero.argtypes, zero.restype = [lane, C.POINTER(C.c_uint64)], C.c_bool
    signs = getattr(lib, f'vive_f{width}_signs')
    signs.argtypes, signs.restype = [lane] + [C.POINTER(C.c_uint64)] * 6, C.c_bool
    lib.seed_round()
    assert signs(infinity + 1, *results[:6]) and lib.retained_flags()
    lib.seed_round()
    assert compare(infinity + 1, 0, *results) and lib.retained_flags()
    score = lane()
    previous = -1
    # Negative NaNs precede -infinity. Each payload and each zero has its own rank.
    for bits in sorted(cases, key=lambda x: -x if x & sign else x):
        assert key(bits | noise, out) and previous < out.value < 2 * sign
        previous = out.value
        assert restore(previous | noise, out) and out.value == bits
        for reverse in (0, 2 * sign - 1):
            assert rank(bits, reverse, score)
            assert score.value == (0 if (bits & (sign - 1)) > infinity else previous ^ reverse)

    def decode(bits):
        return struct.unpack('<f' if width == 32 else '<d', bits.to_bytes(width//8, 'little'))[0]

    classify = [word_op(lib, f'f{width}_bits_{op}') for op in ('is_nan', 'canonical')]
    for bits in cases:
        a = decode(bits)
        nan = math.isnan(a)
        expected = [a < 0, a > 0, a <= 0, a >= 0, False, not nan]
        assert signs(bits, *results[:6]) and [v.value for v in results[:6]] == expected, (width, bits)
        assert zero(bits, out) and out.value == (bits in (0, sign))
        assert finite(bits, out) and out.value == (bits if math.isfinite(a) else quiet)
        raw = bits | noise
        for fn, expected in zip(classify, (nan, quiet if nan else raw)):
            assert fn(raw, out) and out.value == expected, (fn.__name__, raw, out.value)

    for x, y in product(cases, repeat=2):
        a, b = decode(x), decode(y)
        expected = [a == b, a != b, a < b, a <= b, a > b, a >= b,
                    y if b < a else x, y if a < b else x]
        assert compare(x, y, *results) and [v.value for v in results] == expected, (width, x, y)
        assert not_less(x, y) == (not a < b)
        assert not_le(x, y, out) and out.value == (not a <= b)
        if ge:
            assert ge(x, y, out) and out.value == (a >= b)
        if math.isnan(a) or math.isnan(b):
            lo = hi = quiet if math.isnan(a) and math.isnan(b) else y if math.isnan(a) else x
        elif a == b == 0:
            lo, hi = x | y, x & y
        else:
            lo, hi = (x, y) if a < b else (y, x)
        for fn, expected in zip(fns, (a == b, a < b, a <= b, lo, hi)):
            assert fn(x | noise, y, out) and out.value == expected, (fn.__name__, x, y, out.value)


def extrema(lib):
    out = C.c_uint64()
    for fmt, width, fraction in [('f16', 16, 10), ('bf16', 16, 7), ('f32', 32, 23), ('f64', 64, 52)]:
        sign, normal = 1 << (width - 1), 1 << fraction
        infinity = sign - normal
        quiet = infinity + normal // 2
        mask = 2 * sign - 1
        tag = 0xdeadbeef00000000 & ~mask
        values = [s | bits for s in (0, sign) for bits in (0, 1, normal-1, normal, infinity, infinity+1, quiet+7)]
        def rank(raw):
            bits = raw & mask
            return -bits if bits & sign else bits
        for op, select in [('minimum', min), ('maximum', max)]:
            fn = word_op(lib, f'{fmt}_bits_{op}', 3)
            for x, y, flush in product(values, values, (0, 1)):
                value = select((y | tag, x), key=rank)
                if max(x & (sign-1), y & (sign-1)) > infinity:
                    value = quiet
                elif flush and (value & (sign-1)) < normal:
                    value &= sign
                assert fn(x, y | tag, flush, out) and out.value == value, (fmt, op, x, y, flush)


def classify16(lib):
    infinite = word_op(lib, 'half_is_infinite')
    out = C.c_uint64()
    predicates = {
        fmt: [word_op(lib, f'{fmt}_bits_{op}') for op in ('is_finite', 'is_nan', 'canonical')]
        for fmt in ('f16', 'bf16')
    }
    for bits in range(1 << 16):
        x = struct.unpack('<e', bits.to_bytes(2, 'little'))[0]
        bf = struct.unpack('<f', struct.pack('<I', bits << 16))[0]
        tagged = bits | (1 << 32)
        assert infinite(tagged, out) and out.value == math.isinf(x)
        for fmt, value, qnan in (('f16', x, 0x7e00), ('bf16', bf, 0x7fc0)):
            expected = math.isfinite(value), math.isnan(value), qnan if math.isnan(value) else tagged
            for fn, want in zip(predicates[fmt], expected):
                assert fn(tagged, out) and out.value == want, (fn.__name__, hex(bits), out.value, want)


def check(work):
    export(STD/'ieee_bits.vive', work)
    export(STD/'ieee_order.vive', work)
    export(Path(__file__).with_suffix('.vive'), work)
    lib = library(work, 'order', Path(__file__).with_name('round_flags.c'))
    order(lib, 32, 0x7f800000, 0x7fc00000)
    order(lib, 64, 0x7ff0000000000000, 0x7ff8000000000000)
    classify16(lib)
    extrema(lib)
    print('IEEE order matched 144 pairs per precision.')


if __name__ == '__main__':
    run(check)
