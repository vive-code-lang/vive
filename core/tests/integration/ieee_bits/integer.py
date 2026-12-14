"""Check integer conversions and integral rounding across floating formats."""
import ctypes as C
from itertools import product
import math
from pathlib import Path
import struct

from native import STD, check_row_registers, export, library, row_libraries, run, word_op


def rounding(lib):
    for name, oracle in [('f64_ceil_u64', math.ceil), ('f64_trunc_u64', math.trunc)]:
        fn = word_op(lib, name)
        for head in range(4096):
            for fraction in (0, 1, 1 << 51, (1 << 52) - 1):
                bits = (head << 52) | fraction
                x = struct.unpack(">d", bits.to_bytes(8, "big"))[0]
                n = oracle(x) if math.isfinite(x) else -1
                fits = 0 <= n < 1 << 64
                out = C.c_uint64(71)
                assert fn(bits, C.byref(out)) == fits, hex(bits)
                assert out.value == (n if fits else 71), hex(bits)


def integer_casts(lib):
    targets = [('word', C.c_uint64, 0, 2**64 - 1), ('i64', C.c_int64, -2**63, 2**63 - 1),
               ('u8', C.c_uint8, 0, 255), ('Count', C.c_uint64, 1, 7),
               ('Large', C.c_uint64, 2**53 + 1, 2**53 + 4)]
    for width, fmt, arg in [(32, '<f', C.c_uint32), (64, '<d', C.c_uint64)]:
        for name, ty, lo, hi in targets:
            fn = getattr(lib, f'vive_f{width}_as_{name}')
            fn.argtypes, fn.restype = [arg, C.POINTER(ty)], C.c_bool
            # Include both adjacent encodings even when an integer bound rounds to a power of two.
            for point in (lo - 1, lo, hi, hi + 1, -0.75, -0., 0., 7.9, 255.5, math.inf, -math.inf, math.nan):
                center = int.from_bytes(struct.pack(fmt, point), 'little')
                for offset in (-1, 0, 1):
                    bits = (center + offset) % (1 << width)
                    x, = struct.unpack(fmt, bits.to_bytes(width // 8, 'little'))
                    fits = math.isfinite(x) and lo <= math.trunc(x) <= hi
                    out = ty(37)
                    assert fn(bits, out) == fits, (fn.__name__, hex(bits))
                    assert out.value == (math.trunc(x) if fits else 37), (fn.__name__, hex(bits))

    keep = lib.vive_keep_negative
    keep.argtypes, keep.restype = [C.c_uint64, C.POINTER(C.c_int8)], C.c_bool
    for x, want in [(-7.75, -7), (-8., -3), (-1., -1), (-.75, -3), (5., -3), (math.nan, -3)]:
        out = C.c_int8()
        assert keep(int.from_bytes(struct.pack('<d', x), 'little'), out) and out.value == want


def integral_bits(lib):
    out = C.c_uint64()

    def check(fn, bits, mode, expected):
        assert fn(bits, mode, C.byref(out))
        assert out.value == expected, (fn.__name__, hex(bits), mode, hex(out.value), hex(expected))

    for name, width, fraction, bias in [('f16', 16, 10, 15), ('bf16', 16, 7, 127),
                                        ('f32', 32, 23, 127), ('f64', 64, 52, 1023)]:
        round_bits = word_op(lib, name + '_integral', 2)
        flush = word_op(lib, name + '_flush', 2)
        canonical = word_op(lib, name + '_canonical', 2)
        unit, one = 1 << fraction, bias << fraction
        half, two, infinity = one - unit, one + unit, (2*bias + 1) << fraction
        for sign in (0, 1 << (width - 1)):
            away = 3 if sign else 2
            check(round_bits, sign + 1, away, sign + one)
            check(flush, sign + 1, away, sign)
            check(canonical, sign + 1, away, sign + one)
            check(round_bits, sign + half, 0, sign)
            check(round_bits, sign + half, 5, sign + one)
            check(round_bits, sign + one + unit//2, 1, sign + one)
            check(round_bits, sign + one + unit//2, 0, sign + two)
            check(round_bits, sign + two + unit//4, 0, sign + two)
            check(round_bits, sign + two + unit//4, 5, sign + two + unit//2)
            check(round_bits, sign + infinity, 0, sign + infinity)
            check(round_bits, sign + infinity + 1, 0, sign + infinity + 1)
            check(flush, sign + infinity + 1, 0, sign + infinity + 1)
            check(canonical, sign + infinity + 1, 5, infinity + unit//2)
        for mode in (4, 6, 2**64 - 1):
            assert not round_bits(one, mode, C.byref(out))

    half = word_op(lib, 'narrow_half')
    for bits, expected in [(0x45001000, 0x6800), (0x45003000, 0x6802), (0x477ff000, 0x7c00)]:
        assert half(bits, C.byref(out)) and out.value == expected, hex(bits)
    # 2^24 + 2^16 + 1 is past the BF16 midpoint, before any FP32 rounding.
    bfloat = word_op(lib, 'narrow_bfloat')
    assert bfloat(0x4170100010000000, C.byref(out)) and out.value == 0x4b81

    for fmt, name in [('<f', 'truncated'), ('<d', 'truncated64')]:
        truncated = word_op(lib, name, 2)
        for x in (-0.75, -2.75, 255.5, 256, math.inf, math.nan):
            bits = int.from_bytes(struct.pack(fmt, x), 'little')
            if abs(x) < 256:
                check(truncated, bits, 8, math.trunc(x) % (1 << 64))
            else:
                assert not truncated(bits, 8, C.byref(out))

    scaled = word_op(lib, 'scaled', 2)
    check(scaled, -0xfffffe, -150, 0x80000000)
    check(scaled, -0xffffff, -150, 0x80800000)
    check(scaled, 0x1000003, -24, 0x3f800002)
    check(scaled, 0x1ffffff, 103, 0x7f800000)

    live = word_op(lib, 'live_flags', 6)
    assert live(0x3fc00000, 1, 2, 4, 8, 16, C.byref(out))
    assert out.value == 0x40000000 ^ 0x3fc00000 ^ 31
    assert word_op(lib, 'named_result')(0x3fc00000, C.byref(out))
    assert out.value == 0x40000000


def saturating_integer(lib):
    directions = (round, math.trunc, math.ceil, math.floor)
    byte = lib.vive_to_byte
    byte.argtypes = C.c_uint32, C.c_uint64, C.POINTER(C.c_int8)
    byte.restype = C.c_bool
    policies = [
        ('f32_bits_to_saturating_int', 'f', 23, 127, 64, False),
        ('f64_bits_to_saturating_int', 'd', 52, 1023, 64, False),
        ('saturate32', 'f', 23, 127, 32, False),
        ('flush_high', 'f', 23, 127, 32, True),
    ]
    for name, fmt, fraction, bias, carrier, flush_high in policies:
        fn = word_op(lib, name, 2 if flush_high else 4)
        width = struct.calcsize(fmt)
        sign = 1 << (8 * width - 1)
        infinity = (2 * bias + 1) << fraction
        values = {0, 1, (1 << fraction) - 1, 1 << fraction, infinity, infinity + 1}
        # Both sides of half-integers and changes in spacing at the endpoints.
        for x in (0.5, 1.5, 2.5, 127.5, 255.5, 2**fraction, 2**(fraction + 1), 2**31, 2**32, 2**63, 2**64):
            bits = int.from_bytes(struct.pack('<' + fmt, x), 'little')
            values.update((bits - 1, bits, bits + 1))
        widths = {1, 8, 32, carrier, fraction, fraction + 1, fraction + 2}
        destinations = [(8, 1)] if flush_high else list(product(widths, (0, 1)))
        for mag, negative in product(values, (0, sign)):
            bits = mag | negative
            x = struct.unpack('<' + fmt, bits.to_bytes(width, 'little'))[0]
            if flush_high and mag < 1 << fraction:
                x = 0
            for count, signed in destinations:
                low = -(1 << (count - 1)) if signed else 0
                high = (1 << (count - signed)) - 1
                for direction, oracle in enumerate(directions):
                    if math.isnan(x):
                        value = high if flush_high else 0
                    else:
                        rounded = oracle(x) if math.isfinite(x) else x
                        value = max(low, min(high, rounded))
                    out = C.c_uint64()
                    args = (bits, direction) if flush_high else (bits, count, signed, direction)
                    assert fn(*args, out)
                    assert out.value == value % (1 << carrier), (name, hex(bits), count, signed, direction)
                    if fmt == 'f' and not flush_high and count == 8 and signed:
                        result = C.c_int8()
                        assert byte(bits, direction, result) and result.value == value

    checked = word_op(lib, 'rounded_field', 3)
    for bits, count, signed, expected in (
        (0xbfe00000, 8, 1, -1),
        (0xff800000, 16, 1, -32768),
        (0xffc00001, 8, 1, 127),
        (0x5f000000, 64, 0, 1 << 63),
        (0x5f800000, 64, 0, (1 << 64) - 1),
    ):
        out = C.c_uint64()
        assert checked(bits, count, signed, out)
        assert out.value == expected % (1 << 64)
    out = C.c_uint64(17)
    assert not checked(1 << 32, 8, 1, out) and out.value == 17


def f32_integral_rows(work):
    # Each triple holds the binary32 input, its floor, and its nearest i32.
    cases = [
        (0x80000001, 0x80000000, 0), (0x80800000, 0xbf800000, 0),
        (0x3fc00000, 0x3f800000, 2), (0xc0200000, 0xc0400000, 0xfffffffe),
        (0x4effffff, 0x4effffff, 0x7fffff80), (0x4f000000, 0x4f000000, 0x7fffffff),
        (0xff800000, 0xff800000, 0x80000000), (0xff800001, 0x7fc00000, 0),
    ]
    for variant, lib in row_libraries(work, 'native/f32_integral_rows.vive'):
        if variant == 'native':
            for unit in (work/variant).glob('vive_*.c'):
                check_row_registers(unit)
        for column, fn in enumerate((lib.vive_f32_floor_flush_row, lib.vive_f32_to_i32_nearest_even_row), 1):
            fn.argtypes = [C.c_void_p, C.c_size_t] * 2
            fn.restype = C.c_bool
            for count in (9, 128):
                inputs = (cases * 16)[:count]
                values = (C.c_uint32 * count)(*(x[0] for x in inputs))
                lib.seed_round()
                ok = fn(values, C.sizeof(values), None, 0)
                assert lib.retained_flags() and ok
                assert list(values) == [x[column] for x in inputs]


def check(work):
    export(STD/'float_int.vive', work)
    export(Path(__file__).with_name('float_int_issuer.vive'), work)
    lib = library(work)
    integer_casts(lib)
    rounding(lib)
    saturating_integer(lib)
    integral_bits(lib)
    f32_integral_rows(work)
    print('Ceiling and truncation matched 16,384 inputs each.')


if __name__ == '__main__':
    run(check)
