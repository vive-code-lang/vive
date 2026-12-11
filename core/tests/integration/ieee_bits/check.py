"""Compare portable encodings with host IEEE values and Python integers."""
import ctypes as C
from itertools import product
import json
import math
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[3]
OPS = ('eq', 'lt', 'le', 'min_number', 'max_number')


def static_scope(work):
    native = CORE/'.lake/build/bin/nativeC'
    src = work/'scope.vive'
    for expr in ('x + 1.0', 'read()?', '1.0 % 2.0', '0x1 + 2.0'):
        src.write_text(f'fn read() -> v:f64 = 0.0\nfn use(x:f64) -> v:f64 = static({expr})\n')
        p = subprocess.run([native, 'export', src, 'use', 'vive_use'], capture_output=True)
        assert p.returncode and b'static expects decimal literals' in p.stderr, p.stderr
    for expr in ('7 / 2', '0x20', 'u32(3)'):
        src.write_text(f'fn use() -> v:f32 = {expr}\n')
        p = subprocess.run([native, 'export', src, 'use', 'vive_use'], capture_output=True)
        assert p.returncode != 0 and b'expected' in p.stderr, p.stderr
    for name in ('static', 'f32', 'sqrt', 'fma'):
        src.write_text(f'fn {name}(x:word) -> n:word = x + 1\nfn shadow() -> n:word = {name}(2)?\n')
        assert json.loads(subprocess.check_output([native, 'reference', src, 'shadow']))['result'] == 3
    src.write_text('fn sqrt(x:word) -> n:word = x + 1\nfn use() -> v:f64 = static(sqrt(2))\n')
    p = subprocess.run([native, 'export', src, 'use', 'vive_use'], capture_output=True)
    assert p.returncode and b'static expects decimal literals' in p.stderr, p.stderr
    src.write_text("""arithmetic checked ambient
fn constant() -> bits:word
  let x:f32 = static(fma(1.0001220703125, 0.9998779296875, -sqrt(1)))
  return x.bits
""")
    # The product alone rounds to 1. Only a fused step retains -2^-26.
    assert json.loads(subprocess.check_output([native, 'reference', src, 'constant']))['result'] == 0xb2800000
    src.write_text("""type Sample = f32
private fn square_add<T:float>(x k:T) -> out:T = fma(x, x, k)
fn probe() -> bits:word
  let x:Sample = 3
  return square_add(x, -static(16777216 + 1) + 16777216).bits
""")
    # The first argument fixes binary32, so the second rounds to zero.
    assert json.loads(subprocess.check_output([native, 'reference', src, 'probe']))['result'] == 0x41100000


def literals(work):
    # Constructing a constant must preserve a worker's fault-free contract.
    (work/'pair.vive').write_text('fn pair -> a b:f32\n  a = 1.0\n  b = -2.5\n')
    manifest = work/'vive.toml'
    manifest.write_text('[package]\nname="pair"\nversion="1"\nsources=["pair.vive"]\n'
                        '[exports]\npair="vive_pair"\n')
    contract = subprocess.check_output([CORE/'.lake/build/bin/vive', 'package', 'contract',
                                        manifest, '--cache', work/'cache'])
    assert {'withoutRefusal', 'faultFree'} <= set(json.loads(contract)['pair']['ensures'])
    # The first two round to opposite sides of a binary32 midpoint even
    # though they round to the same binary64 value.
    cases = [
        (32, "1.000000059604644775390625", 0x3f800000),
        (32, "1.00000005960464477539062500001", 0x3f800001),
        (32, "7.01e-46", 1),
        (32, "18014399583223809", 0x5a800001),
        (64, "9.6", 0x4023333333333333),
        (64, "5E-324", 1),
        (64, "-0.0", 1 << 63),
        (64, "-1e-999999999", 1 << 63),
        (64, "1e+999999999", 0x7ff0000000000000),
    ]
    source = work/'literals.vive'
    source.write_text("""type Sample = f32

fn convert raw:word -> wide direct twice literal:word
  n := i64.from_bits(raw)
  x := f64(n)
  y := Sample(n)
  z := f32(x)
  k := f32(18014399583223809)
  return x.bits, y.bits, z.bits, k.bits

private fn replace(edit x:f32) -> value:f32
  x = 4
  return 49

fn composed(a b c:f32) -> fused separate root:word
  sum := a * b + c
  let x:f32 = 3
  return fma(a, b, c).bits, sum.bits, sqrt(fma(x, sqrt(replace(edit x)?), x)).bits

private fn identity<T>(item:T) -> value:T
  return item

fn contextual(x:f32) -> rounded left right sign zero overflow quotient:word
  let large:f32 = identity(18014399583223809)?
  a := (1 + 0.5) + x
  b := identity<f32>(x)? * 2
  let negative:f64 = -17
  let minus_zero:f64 = -0
  let too_large:f32 = 1000000000000000000000000000000000000000
  return large.bits, a.bits, b.bits, negative.bits, minus_zero.bits, too_large.bits, 7 / 2
""" + ''.join(f"""private ambient formula{i} f{w}.native_expr x0 * {x}
fn pair{i} x:f{w} -> a b:word
  product = {x} * x
  let native:f{w}
  invoke formula{i} x native ?
  return product.bits, native.bits
""" for i, (w, x, _) in enumerate(cases)))
    subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', source, work, '--public-prefix',
                    'vive_', '--trust-foreign-module', source], check=True)
    return cases


def order(lib, width, infinity, quiet):
    fns = [getattr(lib, f'vive_f{width}_bits_{op}') for op in OPS]
    for fn in fns:
        fn.argtypes = [C.c_uint64, C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
    sign = 1 << (width - 1)
    cases = [s | x for s in (0, sign) for x in (0, 1, infinity-1, infinity, infinity+1, quiet+3)]
    noise = 0xdeadbeef00000000 if width == 32 else 0
    out = C.c_uint64()

    key = getattr(lib, f'vive_f{width}_bits_sort_key')
    restore = getattr(lib, f'vive_f{width}_bits_from_sort_key')
    rank = getattr(lib, f'vive_rank{width}')
    lane = C.c_uint32 if width == 32 else C.c_uint64
    rank.argtypes, rank.restype = [lane, lane, C.POINTER(lane)], C.c_bool
    score = lane()
    for fn in (key, restore):
        fn.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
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

    classify = [getattr(lib, f'vive_f{width}_bits_{op}') for op in ('is_nan', 'canonical')]
    for fn in classify:
        fn.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
    for bits in cases:
        nan = math.isnan(decode(bits))
        raw = bits | noise
        for fn, expected in zip(classify, (nan, quiet if nan else raw)):
            assert fn(raw, out) and out.value == expected, (fn.__name__, raw, out.value)

    for x, y in product(cases, repeat=2):
        a, b = decode(x), decode(y)
        if math.isnan(a) or math.isnan(b):
            lo = hi = quiet if math.isnan(a) and math.isnan(b) else y if math.isnan(a) else x
        elif a == b == 0:
            lo, hi = x | y, x & y
        else:
            lo, hi = (x, y) if a < b else (y, x)
        for fn, expected in zip(fns, (a == b, a < b, a <= b, lo, hi)):
            assert fn(x | noise, y, out) and out.value == expected, (fn.__name__, x, y, out.value)


def rounding(lib):
    for fn, oracle in [(lib.vive_f64_ceil_u64, math.ceil), (lib.vive_f64_trunc_u64, math.trunc)]:
        fn.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
        for head in range(4096):
            for fraction in (0, 1, 1 << 51, (1 << 52) - 1):
                bits = (head << 52) | fraction
                x = struct.unpack(">d", bits.to_bytes(8, "big"))[0]
                n = oracle(x) if math.isfinite(x) else -1
                fits = 0 <= n < 1 << 64
                out = C.c_uint64(71)
                assert fn(bits, C.byref(out)) == fits, hex(bits)
                assert out.value == (n if fits else 71), hex(bits)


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
            fn = getattr(lib, f'vive_{fmt}_bits_{op}')
            fn.argtypes = [C.c_uint64] * 3 + [C.POINTER(C.c_uint64)]
            fn.restype = C.c_bool
            for x, y, flush in product(values, values, (0, 1)):
                value = select((y | tag, x), key=rank)
                if max(x & (sign-1), y & (sign-1)) > infinity:
                    value = quiet
                elif flush and (value & (sign-1)) < normal:
                    value &= sign
                assert fn(x, y | tag, flush, out) and out.value == value, (fmt, op, x, y, flush)


def integral_bits(lib):
    word = C.c_uint64
    out = word()

    def entry(name, count=2):
        fn = getattr(lib, 'vive_' + name)
        fn.argtypes = [word] * count + [C.POINTER(word)]
        fn.restype = C.c_bool
        return fn

    def check(fn, bits, mode, expected):
        assert fn(bits, mode, C.byref(out))
        assert out.value == expected, (fn.__name__, hex(bits), mode, hex(out.value), hex(expected))

    for name, width, fraction, bias in [('f16', 16, 10, 15), ('bf16', 16, 7, 127),
                                        ('f32', 32, 23, 127), ('f64', 64, 52, 1023)]:
        round_bits = entry(name + '_integral')
        flush = entry(name + '_flush')
        canonical = entry(name + '_canonical')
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

    half = entry('narrow_half', 1)
    for bits, expected in [(0x45001000, 0x6800), (0x45003000, 0x6802), (0x477ff000, 0x7c00)]:
        assert half(bits, C.byref(out)) and out.value == expected, hex(bits)
    # 2^24 + 2^16 + 1 is past the BF16 midpoint, before any FP32 rounding.
    bfloat = entry('narrow_bfloat', 1)
    assert bfloat(0x4170100010000000, C.byref(out)) and out.value == 0x4b81

    truncated = entry('truncated')
    check(truncated, 0xbf400000, 8, 0)
    check(truncated, 0xc0300000, 8, (1 << 64) - 2)
    assert not truncated(0x43800000, 8, C.byref(out))

    scaled = entry('scaled')
    check(scaled, -0xfffffe, -150, 0x80000000)
    check(scaled, -0xffffff, -150, 0x80800000)
    check(scaled, 0x1000003, -24, 0x3f800002)
    check(scaled, 0x1ffffff, 103, 0x7f800000)

    live = entry('live_flags', 6)
    assert live(0x3fc00000, 1, 2, 4, 8, 16, C.byref(out))
    assert out.value == 0x40000000 ^ 0x3fc00000 ^ 31
    assert entry('named_result', 1)(0x3fc00000, C.byref(out))
    assert out.value == 0x40000000



def saturating_integer(lib):
    directions = (round, math.trunc, math.ceil, math.floor)
    byte = lib.vive_to_byte
    byte.argtypes = C.c_uint32, C.c_uint64, C.POINTER(C.c_int8)
    byte.restype = C.c_bool
    policies = [
        (lib.vive_f32_bits_to_saturating_int, 'f', 23, 127, 64, False),
        (lib.vive_f64_bits_to_saturating_int, 'd', 52, 1023, 64, False),
        (lib.vive_flush_high, 'f', 23, 127, 32, True),
    ]
    for fn, fmt, fraction, bias, carrier, flush_high in policies:
        fn.argtypes = [C.c_uint64] * (2 if flush_high else 4) + [C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
        width = struct.calcsize(fmt)
        sign = 1 << (8 * width - 1)
        infinity = (2 * bias + 1) << fraction
        values = {0, 1, (1 << fraction) - 1, 1 << fraction, infinity, infinity + 1}
        # Both sides of half-integers and changes in spacing at the endpoints.
        for x in (0.5, 1.5, 2.5, 127.5, 255.5, 2**fraction, 2**(fraction + 1), 2**31, 2**32, 2**63, 2**64):
            bits = int.from_bytes(struct.pack('<' + fmt, x), 'little')
            values.update((bits - 1, bits, bits + 1))
        widths = (1, 8, 32, 64, fraction, fraction + 1, fraction + 2)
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
                    assert out.value == value % (1 << carrier), (fmt, hex(bits), count, signed, direction)
                    if fmt == 'f' and not flush_high and count == 8 and signed:
                        result = C.c_int8()
                        assert byte(bits, direction, result) and result.value == value

    checked = lib.vive_rounded_field
    checked.argtypes = [C.c_uint64] * 3 + [C.POINTER(C.c_uint64)]
    checked.restype = C.c_bool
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


def compact_float(lib):
    row = lib.vive_compact_row
    row.argtypes = [C.c_void_p, C.c_size_t] * 2 + [C.c_uint64] * 5
    row.restype = C.c_bool
    src = struct.pack('<5I', 0x3a800000, 0x3a800001, 0x3f880001, 0xff800000, 0xff800001)
    dst = C.create_string_buffer(5)
    assert not row(dst, len(dst), src, 12, 5, 4, 7, 1, 1)
    assert dst.raw == bytes([0, 1, 0x39, 0, 0])
    assert row(dst, len(dst), src, len(src), 5, 4, 7, 1, 1)
    assert dst.raw == bytes([0, 1, 0x39, 0xfe, 0xff])
    fallback = struct.pack('<2I', 0x3f800000, 0xff800000)
    assert row(dst, len(dst), fallback, len(fallback), 2, 7, 63, 0, 1)
    assert dst.raw[:2] == bytes([63, 254])

    pair = lib.vive_compact_pair
    pair.argtypes = [C.c_void_p, C.c_size_t] * 3 + [C.c_uint64] * 4
    pair.restype = C.c_bool
    target = C.create_string_buffer(2048)
    assert not pair(target, len(target), b'\x38\x38', 2, b'\xb8', 1, 2, 4, 7, 1)
    assert target.raw[:16] == struct.pack('<4I', 0x3f800000, 0xbf800000, 0, 0)
    codes = bytes(range(256))
    table = (C.c_uint32 * 256)()
    decode = lib.vive_fp8_decode_table
    decode.argtypes = [C.c_uint64] * 3 + [C.POINTER(C.c_uint32)]
    decode.restype = C.c_bool
    read = lib.vive_fp8_bits_to_f32_bits
    write = lib.vive_f32_bits_to_fp8_bits
    signed = lib.vive_compact_signed_byte
    limited = lib.vive_compact_limited
    asymmetric = lib.vive_compact_asymmetric
    out = C.c_uint64()
    for fn, n in [(read, 4), (write, 5), (signed, 1), (limited, 1), (asymmetric, 1)]:
        fn.argtypes = [C.c_uint64] * n + [C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool

    def check(fn, *case):
        *args, expected = case
        assert fn(*args, out) and out.value == expected, (fn.__name__, args, hex(out.value), hex(expected))

    for width, bias, extend in [(3, 3, 0), (4, 6, 1), (4, 124, 1), (4, 7, 0), (4, 7, 1), (5, 15, 0), (5, 15, 1)]:
        assert decode(width, bias, extend, table)
        assert pair(target, len(target), codes, 256, codes[::-1], 256, 256, width, bias, extend)
        assert list(struct.iter_unpack('<II', target.raw)) == list(zip(table, reversed(table)))
        unit = 1 << (7 - width)
        terminal = 127 if extend else 128 - unit
        for code in range(256):
            mag = code & 127
            exp, frac = divmod(mag, unit)
            output = code
            if mag < terminal:
                value = math.ldexp(bool(exp) + frac / unit, max(exp, 1) - bias)
                bits = int.from_bytes(struct.pack('<f', value), 'little')
            elif mag == terminal and not extend:
                bits = 0x7f800000
            else:
                bits = 0x7fc00000
                output = (code & 128) | terminal | (unit >> 1)
            bits |= (code & 128) << 24
            assert table[code] == bits, (width, bias, extend, code)
            check(read, code, width, bias, extend, bits)
            check(write, bits, width, bias, extend, 0, output)

    check(limited, 1, (2 << 6) + (1 << 5))
    check(write, 0x3f880000, 4, 7, 1, 1, 0x38)
    check(write, 0xbf980000, 4, 7, 1, 1, 0xba)
    check(write, 0x43e80000, 4, 7, 1, 0, 0x7e)
    check(write, 0x43e80001, 4, 7, 1, 0, 0x7f)
    check(write, 0xc3e80001, 4, 7, 1, 1, 0xfe)
    check(write, 0x40800000, 4, -1, 1, 0, 8)
    check(write, 0xff800000, 5, 15, 0, 1, 0xfb)
    check(write, 1, 4, 150, 1, 0, 8)
    check(read, 4, 4, 150, 1, 0)
    check(read, 12, 4, 150, 1, 2)
    check(read, 1, 4, -2**31, 0, 0x7f800000)
    check(read, 0x81, 4, 2**31 - 1, 0, 0x80000000)
    check(signed, 0xff, 0xbf80)
    check(asymmetric, 0x3f98, 0x3a)
    check(asymmetric, 0x7fc0, 1)
    check(asymmetric, 0xffc0, 129)


def binary16(lib):
    exact = lib.vive_f16_bits_to_f32_bits
    quiet = lib.vive_f16_bits_to_quiet_f32_bits
    canonical = lib.vive_f16_bits_to_canonical_f32_bits
    narrow = lib.vive_f32_bits_to_f16_bits
    narrow64 = lib.vive_f64_bits_to_f16_bits
    raw32 = lib.vive_f32_bits_to_raw_f16_bits
    raw64 = lib.vive_f64_bits_to_raw_f16_bits
    out = C.c_uint64()
    cases = {fn.__name__: [] for fn in (exact, quiet, canonical, narrow)}
    predicates = {
        fmt: [getattr(lib, f'vive_{fmt}_bits_{op}') for op in ('is_finite', 'is_nan', 'canonical')]
        for fmt in ('f16', 'bf16')
    }
    for fn in (exact, quiet, canonical, narrow, narrow64, raw32, raw64, *predicates['f16'], *predicates['bf16']):
        fn.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool

    def check(fn, bits, expected):
        assert fn(bits, out) and out.value == expected, (fn.__name__, hex(bits), hex(out.value))
        cases[fn.__name__].append((bits, expected))

    def f32(x):
        return int.from_bytes(struct.pack('<f', x), 'little')

    for bits in range(1 << 16):
        x = struct.unpack('<e', bits.to_bytes(2, 'little'))[0]
        bf = struct.unpack('<f', struct.pack('<I', bits << 16))[0]
        tagged = bits | (1 << 32)
        for fmt, value, qnan in (('f16', x, 0x7e00), ('bf16', bf, 0x7fc0)):
            expected = math.isfinite(value), math.isnan(value), qnan if math.isnan(value) else tagged
            for fn, want in zip(predicates[fmt], expected):
                assert fn(tagged, out) and out.value == want, (fn.__name__, hex(bits), out.value, want)
        wide = f32(x)
        if math.isnan(x):
            wide = ((bits & 0x8000) << 16) | 0x7f800000 | ((bits & 1023) << 13)
        check(exact, bits, wide)
        assert raw32(wide | (1 << 32), out) and out.value == bits
        if math.isnan(x):
            wide |= 0x400000
        check(quiet, bits | 0xabcd0000, wide)
        check(canonical, bits, 0x7fc00000 if math.isnan(x) else wide)
        check(narrow, wide | (1 << 32), 0x7e00 if math.isnan(x) else bits)
        if bits < 0x7c00:
            # At overflow, the next value before exponent clipping is 65536.
            y = 65536 if bits == 0x7bff else struct.unpack('<e', (bits + 1).to_bytes(2, 'little'))[0]
            mid = f32((x + y) / 2)
            for raw, rounded in [(mid-1, bits), (mid, bits + bits % 2), (mid+1, bits+1)]:
                check(narrow, raw, rounded)
                check(narrow, raw | 0x80000000, rounded | 0x8000)
            # Both binary64 neighbors would collapse to the midpoint via binary32.
            mid64 = int.from_bytes(struct.pack('<d', (x + y) / 2), 'little')
            for raw, rounded in [(mid64-1, bits), (mid64, bits + bits % 2), (mid64+1, bits+1)]:
                for sign in (0, 1):
                    assert narrow64(raw | sign << 63, out) and out.value == rounded | sign << 15
    for bits in (0x7f800001, 0xff800001):
        check(narrow, bits, 0x7e00)
        assert raw32(bits, out) and out.value == (bits >> 16 & 0x8000 | 0x7c01)
    for sign in (0, 1):
        for payload in (1, 0x155 << 42, 0x201 << 42, (1 << 52)-1):
            bits = sign << 63 | 0x7ff0000000000000 | payload
            assert narrow64(bits, out) and out.value == 0x7e00
            assert raw64(bits, out) and out.value == (sign << 15 | 0x7c00 | max(1, payload >> 42))
    return cases


def row_library(work, module, variant, foreign=False):
    source = CORE/'std'/f'{module}.vive'
    grants = [] if variant == 'checked' else ['--trust-asm-module', source]
    if grants and foreign:
        grants += ['--trust-foreign-module', source]
    dest = work/variant
    subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', source, dest,
                    '--public-prefix', 'vive_', *grants], check=True)
    (dest/'round_flags.c').write_text("""
#include <fenv.h>
static fenv_t saved;
void seed_round(void) {
    feholdexcept(&saved);
    fesetround(FE_DOWNWARD);
    feraiseexcept(FE_DIVBYZERO);
}
int retained_flags(void) {
    int flags = fetestexcept(FE_ALL_EXCEPT);
    int rounded = fegetround() == FE_DOWNWARD;
    fesetenv(&saved);
#if defined(__aarch64__)
    return rounded && flags == FE_DIVBYZERO;
#else
    return rounded && (flags & FE_DIVBYZERO) != 0;
#endif
}
""")
    flags = ['-DVIVE_DISABLE_ASM'] if variant == 'portable' else []
    target = work/f'{variant}.so'
    subprocess.run([os.getenv('CC', 'cc'), '-shared', '-fPIC', '-O2', *flags, '-I', CORE/'runtime',
                    *dest.glob('*.c'), '-o', target], check=True)
    return C.CDLL(str(target))


def binary16_rows(work, cases):
    transcoded = []
    for bits, wide in cases['vive_f16_bits_to_f32_bits']:
        hi, lo = divmod(wide, 65536)
        value = hi + (lo > 32768 or lo == 32768 and hi & 1)
        if (bits & 0x7fff) > 0x7c00:
            value = 0x7fc0 | (bits & 0x8000)
        transcoded.append((bits, value))
    for variant in ('native', 'portable', 'checked'):
        module = 'float16_rows' if variant == 'checked' else 'binary16_rows'
        lib = row_library(work, module, variant)
        if variant == 'native':
            for unit in (work/variant).glob('vive_*.c'):
                check_row_registers(unit)

        def row(fn, src, expected, *args):
            fn.argtypes = [C.c_void_p, C.c_size_t] * 2 + [C.c_uint64] * len(args)
            fn.restype = C.c_bool
            out = C.create_string_buffer(len(expected))
            assert not fn(out, len(out), src, len(src)-1, *args) and not any(out.raw)
            assert fn(out, len(out), src, len(src), *args) and out.raw == expected, fn.__name__

        cast = lib.vive_f16_bits_to_signed_nan_bf16_bits
        cast.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
        cast.restype = C.c_bool
        val = C.c_uint64()
        for bits, expected in transcoded:
            assert cast(bits | 0xabcd0000, val) and val.value == expected
        finite = lib.vive_f16_to_finite_bf16_row
        finite.argtypes = [C.c_void_p, C.c_size_t] * 2
        finite.restype = C.c_bool
        # Start with a signaling NaN, then isolate an infinity in a short final group.
        for pairs, ok in [([transcoded[0xfc01]] + transcoded, False),
                          (transcoded[:16] + [transcoded[0xfc00]], False),
                          (transcoded[:0x7c00] + transcoded[0x8000:0xfc00], True)]:
            src = b''.join(x.to_bytes(2, 'little') for x, _ in pairs)
            expected = b''.join(y.to_bytes(2, 'little') for _, y in pairs)
            lib.seed_round()
            row(lib.vive_f16_to_signed_nan_bf16_row, src, expected)
            out = C.create_string_buffer(len(src))
            assert not finite(out, len(out)-1, src, len(src)-1) and not any(out.raw)
            assert finite(out, len(out), src, len(src)) == ok and out.raw == expected
            assert lib.retained_flags()

        # Signed BF16 narrowing with padded, reversed rows and a one-cell tail.
        # Include zero, subnormal ties, a signaling NaN and the overflow midpoint.
        cases_bf = [(0x80000000, 0x8000), (0x00008000, 0), (0x80018000, 0x8002),
                    (0xff800001, 0xffc0), (0x7f7f8000, 0x7f80)]
        lines = [(cases_bf * 52)[i:i+257] for i in range(2)]
        src = b'x'.join(b''.join(x.to_bytes(4, 'little') for x, _ in line) for line in lines)
        expected = b''.join(y.to_bytes(2, 'little') for line in reversed(lines) for _, y in line)
        lib.seed_round()
        row(lib.vive_convert_float16_rows, src, expected, 2, 257, -1029, 4, 5)
        assert lib.retained_flags()

        for policy in ('', 'quiet_', 'canonical_'):
            pairs = cases[f'vive_f16_bits_to_{policy}f32_bits']
            pairs = pairs + pairs[-3:]
            expected = b''.join(y.to_bytes(4, 'little') for _, y in pairs)
            for stride in (2, 4, 7):
                src = (b'\xa5'*(stride-2)).join((x & 65535).to_bytes(2, 'little') for x, _ in pairs)
                lib.seed_round()
                row(getattr(lib, f'vive_f16_to_{policy}f32_row'), src, expected, stride)
                assert lib.retained_flags()
                if not policy and stride == 4:
                    buf = C.create_string_buffer(src + b'\xa5\xa5', len(expected))
                    lib.vive_f16_to_f32_words.restype = C.c_bool
                    assert lib.vive_f16_to_f32_words(buf, C.c_size_t(len(buf))) and buf.raw == expected
        pairs = cases['vive_f32_bits_to_f16_bits']
        src = b''.join((x & 0xffffffff).to_bytes(4, 'little') for x, _ in pairs)
        row(lib.vive_f32_to_f16_row, src, b''.join(y.to_bytes(2, 'little') for _, y in pairs))
        words = b''.join((0xabcd0000 | y).to_bytes(4, 'little') for _, y in pairs)
        row(lib.vive_f32_to_f16_words, src, words, 0xabcd)
        inplace = lib.vive_f32_to_f16_words_inplace
        inplace.argtypes = [C.c_void_p, C.c_size_t, C.c_uint64]
        inplace.restype = C.c_bool
        buf = C.create_string_buffer(src, len(src))
        assert not inplace(buf, len(buf), 65536) and buf.raw == src
        assert not inplace(buf, len(buf)-1, 0) and buf.raw == src
        assert inplace(buf, len(buf), 0xabcd) and buf.raw == words

        pairs = cases['vive_f16_bits_to_canonical_f32_bits']
        pairs = pairs + pairs[:6]
        src = b''.join(x.to_bytes(2, 'little') for x, _ in pairs)
        split = b''.join(y.to_bytes(4, 'little') for _, y in pairs[::2] + pairs[1::2])
        row(lib.vive_f16_pairs_to_canonical_f32_rows, src, split)

        for columns in (8, 17):
            blocks = [pairs[i:i+2*columns] for i in (0, 0x7bf8, 0xfbf8)]
            packed = b''.join(x.to_bytes(2, 'little') for block in blocks for x, _ in block)
            split = b''.join(y.to_bytes(4, 'little') for block in blocks for _, y in block[::2] + block[1::2])
            lib.seed_round()
            row(lib.vive_f16_pairs_to_canonical_f32_blocks, packed, split, columns)
            assert lib.retained_flags()

        # Reverse both strides. A 17-column row exercises the last single
        # lane with exactly one input cell available at the boundary.
        keys = (0x3f800000, 0xff812345, 0xff800001)
        halves = (0x3c00, 0xfc09, 0xfc01)
        bfloat = (0x3f80, 0xff81, 0xffa3)
        canonical = (0x3f800000, 0x7fc00000, 0x7fc00000)
        maps = [
            (keys, (0x3c00, 0x7e00, 0x7e00)), (keys, (0x3f80, 0x7fc0, 0x7fc0)),
            (halves, canonical), (bfloat, canonical),
            (keys, halves), (keys, (0x3f80, 0xffc0, 0xffc0)),
            (halves, (0x3f800000, 0xff812000, 0xff802000)), (bfloat, tuple(x << 16 for x in bfloat)),
        ]
        chooser = lib.vive_float16_map
        chooser.argtypes, chooser.restype = [C.c_uint64]*3 + [C.POINTER(C.c_uint64)], C.c_bool
        inplace = lib.vive_convert_float16_inplace
        inplace.argtypes, inplace.restype = [C.c_void_p, C.c_size_t, C.c_uint64], C.c_bool
        for mode, (inputs, outputs) in enumerate(maps):
            policy = C.c_uint64()
            assert chooser(mode & 1, mode & 2, mode & 4, policy)
            unit, size = (2, 4) if mode & 2 else (4, 2)
            values = inputs * 17
            src = b'\xa5'.join(x.to_bytes(unit, 'little') for x in reversed(values))
            expected = b''.join(x.to_bytes(size, 'little') for x in outputs * 17)
            step = -(unit + 1)
            row(lib.vive_convert_float16_rows, src, expected, 3, 17, step*17, step, policy)
            row(lib.vive_convert_float16_rows, inputs[1].to_bytes(unit, 'little'),
                outputs[1].to_bytes(size, 'little') * 33, 1, 33, 0, 0, policy)
            raw = b''.join(x.to_bytes(4, 'little') for x in values)
            buf = C.create_string_buffer(raw, len(raw))
            assert inplace(buf, len(buf), policy) and buf.raw == expected + raw[len(expected):]


def check_row_registers(unit):
    # The row kernels use named operands for inputs. Literal numbered Arm
    # registers and x86 vector registers are scratch, including narrow aliases.
    # Test the expanded clobbers even on a host that skips that target.
    def registers(text):
        names = re.findall(r'\b([wxvq]|[xyz]mm|k)(\d+)\b', text)
        bank = {'w': 'x', 'q': 'v', 'xmm': 'zmm', 'ymm': 'zmm'}
        return {bank.get(kind, kind) + number for kind, number in names}

    for block in re.findall(r'__asm__\s+volatile\s*\((.*?)\);', unit.read_text(), re.S):
        body, clobbers = block.rsplit(':', 1)
        missing = registers(body) - registers(clobbers)
        assert not missing, (unit.name, missing)


def f32_integral_rows(work):
    # Each triple holds the binary32 input, its floor, and its nearest i32.
    cases = [
        (0x80000001, 0x80000000, 0), (0x80800000, 0xbf800000, 0),
        (0x3fc00000, 0x3f800000, 2), (0xc0200000, 0xc0400000, 0xfffffffe),
        (0x4effffff, 0x4effffff, 0x7fffff80), (0x4f000000, 0x4f000000, 0x7fffffff),
        (0xff800000, 0xff800000, 0x80000000), (0xff800001, 0x7fc00000, 0),
    ]
    for variant in ('native', 'portable'):
        lib = row_library(work, 'native/f32_integral_rows', variant)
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


def int32_rows(work):
    word = C.c_uint64
    view = [C.c_void_p, C.c_size_t]
    for variant in ('native', 'portable', 'checked'):
        module = 'int32_rows' if variant == 'checked' else 'native/int32_rows'
        lib = row_library(work, module, variant, foreign=True)
        rows = lib.vive_convert_int32_rows
        rows.argtypes, rows.restype = view * 2 + [word] * 7, C.c_bool
        pack = lib.vive_convert_int32_inplace
        pack.argtypes, pack.restype = view + [word] * 3, C.c_bool
        # This qword sits one bit above a binary32 midpoint. The two signs
        # round in opposite directions for the directed modes.
        x = (1 << 54) + (1 << 30) + 1
        src = struct.pack('<qq', -x, x)
        dst = C.create_string_buffer(2 * 17 * 4)
        for direction, (up, down) in enumerate(((1, 1), (0, 0), (1, 0), (0, 1), (1, 1))):
            args = (2, 17, -8, 0, 64, 3, direction)
            before = dst.raw
            assert not rows(dst, len(dst), src, len(src)-1, *args) and dst.raw == before
            success = rows(dst, len(dst), src, len(src), *args)
            if variant == 'checked' and direction == 4:
                assert not success and dst.raw == before
            else:
                assert success
                assert dst.raw == struct.pack('<I', 0x5a800000 + up)*17 + struct.pack('<I', 0xda800000 + down)*17

        if variant != 'checked':
            # An odd packed row crosses the vector boundary. The final
            # negative NaN saturates high, just like the initial one.
            words = struct.pack('<7I', 0xffc00001, 0x7f800000, 0xff800000,
                                0x4f800000, 0x40200000, 0xc0200000, 0xffc00001)
            for policy, hi, lo, neg in ((4, 0xffffffff, 0, 0), (5, 0x7fffffff, 0x80000000, 0xfffffffd)):
                expected = struct.pack('<7I', hi, hi, lo, hi, 2, neg, hi)
                buf = C.create_string_buffer(words, len(words))
                args = (1, 7, 28, 4, 32, policy, 4)
                assert not rows(buf, len(buf), words, len(words)-1, *args) and buf.raw == words
                lib.seed_round()
                ok = rows(buf, len(buf), words, len(words), *args)
                assert lib.retained_flags() and ok and buf.raw == expected
                buf.raw = words
                lib.seed_round()
                ok = pack(buf, len(buf), 32, policy, 4)
                assert lib.retained_flags() and ok and buf.raw == expected

        src = struct.pack('<4I', 0xff800001, 0xff800000, 0x40200000, 0xc0600000) * 9
        for direction in (0, 4) if variant != 'checked' else (0,):
            expected = bytes((127, 128, 2, 252)) * 9
            for policy in (5, 11):
                buf = C.create_string_buffer(src, len(src))
                assert not pack(buf, len(buf)-1, 8, policy, direction) and buf.raw == src
                assert pack(buf, len(buf), 8, policy, direction)
                assert buf.raw == expected + src[len(expected):]

            wide = C.create_string_buffer(36 * 8)
            assert rows(wide, len(wide), src, len(src), 4, 9, 36, 4, 64, 11, direction)
            assert wide.raw == struct.pack('<4q', (1 << 63) - 1, -(1 << 63), 2, -4)*9

            ints = struct.pack('<3i', -(1 << 31), 7, (1 << 31)-1) * 12
            assert rows(wide, len(wide), ints, len(ints), 1, 36, 0, 4, 64, 8, direction)
            assert wide.raw == struct.pack('<3Q', 0, 7, (1 << 31)-1) * 12

        if variant != 'checked':
            alias = lib.vive_native_int32_load_inplace
            alias.argtypes, alias.restype = view + [word]*4, C.c_bool
            raw = bytes(range(68))
            buf = C.create_string_buffer(raw, len(raw))
            assert not alias(buf, len(buf)-1, 17, 1, 8, 0) and buf.raw == raw
            if alias(buf, len(buf), 17, 1, 8, 0):
                # Byte 16 holds the fifth expanded cell after the first group.
                assert buf.raw == struct.pack('<17I', *range(16), 4)
            else:
                assert buf.raw == raw
            # A zero stride reads cell zero again after each in-place store.
            raw = struct.pack('<I', 1) + bytes(32*4)
            buf = C.create_string_buffer(raw, len(raw))
            if alias(buf, len(buf), 33, 0, 32, 2):
                assert buf.raw == struct.pack('<f', 1)*16 + struct.pack('<f', 0x3f800000)*17
            else:
                assert buf.raw == raw


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        static_scope(out)
        cases = literals(out)
        modules = ('ieee_bits', 'ieee_order', 'float_int', 'compact_float_bits', 'binary16')
        sources = [CORE/'std'/f'{module}.vive' for module in modules]
        sources.append(Path(__file__).with_name('float_int_issuer.vive'))
        for source in sources:
            module = source.stem
            if module == 'ieee_order':
                (out/'ieee_formats.vive').write_bytes((source.parent/'ieee_formats.vive').read_bytes())
                custom = out/'order.vive'
                custom.write_text(source.read_text() + """
instantiate FloatNumberKey rank32 u32 f32.inf.bits
instantiate FloatNumberKey rank64 u64 f64.inf.bits
""")
                source = custom
            if module == 'compact_float_bits':
                custom = out/'compact.vive'
                custom.write_text(source.read_text() + """
fn compact_row edit output:mutbytes input:bytes n e b ext sat:word
  expand NarrowFP8Row n output input e b ext sat

fn compact_pair edit output:mutbytes left right:bytes n e b ext:word
  expand DecodeFP8Cells n i [left a, right b2] e b ext
    output.u32le[8 * i] = a
    output.u32le[8 * i + 4] = b2

fn compact_limited mag -> value
  fraction offset = 2 3
  shift need = 6 1
  expand AlignCompactMagnitude shift need

fn compact_signed_byte code -> bits
  layout := CompactFloatDecoder(8, 256, 134, 256, 256, 255, 128)
  return decode_compact_bf16(code, layout)

fn compact_asymmetric bits -> code
  layout := CompactFloatEncoder(3, 121, 128, 127, 255, 1, 129)
  return encode_compact_bf16(bits, layout)
""")
                source = custom
            subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', source,
                            out, '--public-prefix', 'vive_'], check=True)
        subprocess.run([os.getenv('CC', 'cc'), '-shared', '-fPIC', '-O2', '-I', CORE/'runtime',
                        *out.glob('*.c'), '-o', out/'bits.so'], check=True)
        lib = C.CDLL(str(out/'bits.so'))
        for i, (width, literal, expected) in enumerate(cases):
            fn = getattr(lib, f'vive_pair{i}')
            fn.argtypes = [C.c_uint32 if width == 32 else C.c_uint64, *[C.POINTER(C.c_uint64)]*2]
            fn.restype = C.c_bool
            a, b = C.c_uint64(), C.c_uint64()
            assert fn(0x3f800000 if width == 32 else 0x3ff0000000000000, a, b)
            assert a.value == b.value == expected, (literal, hex(a.value), hex(b.value))
        # 2^54 + 2^30 + 1 rounds above the binary32 halfway point.
        # Rounding via binary64 first loses the final bit.
        values = [C.c_uint64() for _ in range(7)]
        lib.vive_contextual.argtypes = [C.c_uint64] + [C.POINTER(C.c_uint64)] * len(values)
        lib.vive_contextual.restype = C.c_bool
        assert lib.vive_contextual(0x3f800000, *(C.byref(x) for x in values))
        assert [v.value for v in values] == [
            0x5a800001, 0x40200000, 0x40000000, 0xc031000000000000, 1 << 63, 0x7f800000, 3
        ]
        lib.vive_composed.argtypes = [C.c_uint32] * 3 + [C.POINTER(C.c_uint64)] * 3
        lib.vive_composed.restype = C.c_bool
        assert lib.vive_composed(0x3f800400, 0x3f7ff800, 0xbf800000, *(C.byref(x) for x in values[:3]))
        # Reading 3 before the edit and 4 afterward gives sqrt(3 * 7 + 4).
        assert [v.value for v in values[:3]] == [0xb2800000, 0, 0x40a00000]
        values = values[:4]
        lib.vive_convert.argtypes = [C.c_uint64] + [C.POINTER(C.c_uint64)] * len(values)
        lib.vive_convert.restype = C.c_bool
        for n, direct, twice in [(-(1 << 63), 0xdf000000, 0xdf000000),
                                  (18014399583223809, 0x5a800001, 0x5a800000)]:
            assert lib.vive_convert(n, *(C.byref(x) for x in values))
            wide = int.from_bytes(struct.pack('<d', float(n)), 'little')
            assert [v.value for v in values] == [wide, direct, twice, 0x5a800001]
        order(lib, 32, 0x7f800000, 0x7fc00000)
        order(lib, 64, 0x7ff0000000000000, 0x7ff8000000000000)
        rounding(lib)
        saturating_integer(lib)
        extrema(lib)
        integral_bits(lib)
        compact_float(lib)
        binary16_rows(out/'rows', binary16(lib))
        int32_rows(out/'integers')
        f32_integral_rows(out/'integral_rows')
    print('IEEE order matched 144 pairs per precision. Ceiling and truncation matched 16,384 inputs each.')
    print('All binary16 encodings and both signs of each rounding boundary matched.')
