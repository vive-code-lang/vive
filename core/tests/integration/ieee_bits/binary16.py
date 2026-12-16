"""Compare scalar and row conversions at every binary16 rounding boundary."""
import ctypes as C
import math
import struct

from native import STD, check_row_registers, export, library, row_libraries, run, word_op


def binary16(lib):
    exact = word_op(lib, 'f16_bits_to_f32_bits')
    quiet = word_op(lib, 'f16_bits_to_quiet_f32_bits')
    canonical = word_op(lib, 'f16_bits_to_canonical_f32_bits')
    narrow = word_op(lib, 'f32_bits_to_f16_bits')
    narrow64 = word_op(lib, 'f64_bits_to_f16_bits')
    raw32 = word_op(lib, 'f32_bits_to_raw_f16_bits')
    raw64 = word_op(lib, 'f64_bits_to_raw_f16_bits')
    out = C.c_uint64()
    cases = {fn.__name__: [] for fn in (exact, quiet, canonical, narrow)}

    def check(fn, bits, expected):
        assert fn(bits, out) and out.value == expected, (fn.__name__, hex(bits), hex(out.value))
        cases[fn.__name__].append((bits, expected))

    def f32(x):
        return int.from_bytes(struct.pack('<f', x), 'little')

    for bits in range(1 << 16):
        x = struct.unpack('<e', bits.to_bytes(2, 'little'))[0]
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


def binary16_rows(work, cases):
    transcoded = []
    for bits, wide in cases['vive_f16_bits_to_f32_bits']:
        hi, lo = divmod(wide, 65536)
        value = hi + (lo > 32768 or lo == 32768 and hi & 1)
        if (bits & 0x7fff) > 0x7c00:
            value = 0x7fc0 | (bits & 0x8000)
        transcoded.append((bits, value))
    for variant, lib in row_libraries(work, 'binary16_rows.vive', 'float16_rows.vive'):
        if variant == 'native':
            for unit in (work/variant).glob('vive_*.c'):
                check_row_registers(unit)

        def row(fn, src, expected, *args):
            fn.argtypes = [C.c_void_p, C.c_size_t] * 2 + [C.c_uint64] * len(args)
            fn.restype = C.c_bool
            out = C.create_string_buffer(len(expected))
            assert not fn(out, len(out), src, len(src)-1, *args) and not any(out.raw)
            assert fn(out, len(out), src, len(src), *args) and out.raw == expected, fn.__name__

        cast = word_op(lib, 'f16_bits_to_signed_nan_bf16_bits')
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
        assert lib.vive_f16_pairs_to_canonical_f32_rows(None, 0, None, 0)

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
        chooser = word_op(lib, 'float16_map', 3)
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
            raw = b''.join(x.to_bytes(unit, 'little') + b'\xa5'*(4-unit) for x in values)
            buf = C.create_string_buffer(raw, len(raw))
            assert inplace(buf, len(buf), policy) and buf.raw == expected + raw[len(expected):]


def check(work):
    export(STD/'binary16.vive', work)
    binary16_rows(work, binary16(library(work)))
    print('All binary16 encodings and both signs of each rounding boundary matched.')


if __name__ == '__main__':
    run(check)
