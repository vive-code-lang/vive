"""Exercise FP8 maps and compact encodings."""
import ctypes as C
import math
from pathlib import Path
import struct

from native import STD, export, library, run, word_op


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
    for n in (2, 256):
        dst = C.create_string_buffer(8 * n)
        assert not pair(dst, len(dst), b'\x38\x38', 2, b'\xb8', 1, n, 4, 7, 1)
        assert dst.raw[:16] == struct.pack('<4I', 0x3f800000, 0xbf800000, 0, 0)
    codes = bytes(range(256))
    target = C.create_string_buffer(8 * len(codes))
    table = (C.c_uint32 * 256)()
    decode = lib.vive_fp8_decode_table
    decode.argtypes = [C.c_uint64] * 3 + [C.POINTER(C.c_uint32)]
    decode.restype = C.c_bool
    read = word_op(lib, 'fp8_bits_to_f32_bits', 4)
    nominal = word_op(lib, 'fp8_nominal_bits', 3)
    write = word_op(lib, 'f32_bits_to_fp8_bits', 5)
    signed = word_op(lib, 'compact_signed_byte')
    limited = word_op(lib, 'compact_limited')
    asymmetric = word_op(lib, 'compact_asymmetric')
    out = C.c_uint64()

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
            if (width, bias) in ((4, 7), (5, 15)):
                check(nominal, 0xff00 | code, width, extend, bits)
            check(write, bits, width, bias, extend, 0, output)

    out.value = 42
    assert not nominal(0, 3, 0, out) and out.value == 42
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


def check(work):
    export(STD/'compact_float_bits.vive', work)
    export(Path(__file__).with_suffix('.vive'), work)
    compact_float(library(work))


if __name__ == '__main__':
    run(check)
