"""Compare portable encodings with host IEEE values and Python integers."""
import ctypes as C
from itertools import product
import math
import os
from pathlib import Path
import struct
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[3]
OPS = ('eq', 'lt', 'le', 'min_number', 'max_number')


def order(lib, width, infinity, quiet):
    fns = [getattr(lib, f'vive_f{width}_bits_{op}') for op in OPS]
    for fn in fns:
        fn.argtypes = [C.c_uint64, C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
    sign = 1 << (width - 1)
    cases = [s | x for s in (0, sign) for x in (0, 1, infinity-1, infinity, infinity+1, quiet+3)]
    noise = 0xdeadbeef00000000 if width == 32 else 0
    out = C.c_uint64()
    for x, y in product(cases, repeat=2):
        a, b = (struct.unpack('<f' if width == 32 else '<d', v.to_bytes(width//8, 'little'))[0]
                for v in (x, y))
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


def binary16(lib):
    quiet = lib.vive_f16_bits_to_quiet_f32_bits
    canonical = lib.vive_f16_bits_to_canonical_f32_bits
    narrow = lib.vive_f32_bits_to_f16_bits
    out = C.c_uint64()
    for fn in (quiet, canonical, narrow):
        fn.argtypes = [C.c_uint64, C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool

    def check(fn, bits, expected):
        assert fn(bits, out) and out.value == expected, (fn.__name__, hex(bits), hex(out.value))

    def f32(x):
        return int.from_bytes(struct.pack('<f', x), 'little')

    for bits in range(1 << 16):
        x = struct.unpack('<e', bits.to_bytes(2, 'little'))[0]
        wide = f32(x)
        if math.isnan(x):
            wide = ((bits & 0x8000) << 16) | 0x7fc00000 | ((bits & 1023) << 13)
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
    for bits in (0x7f800001, 0xff800001):
        check(narrow, bits, 0x7e00)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for module in ('ieee_order', 'float_int', 'binary16'):
            subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', CORE/'std'/f'{module}.vive',
                            out, '--public-prefix', 'vive_'], check=True)
        subprocess.run([os.getenv('CC', 'cc'), '-shared', '-fPIC', '-O2', '-I', CORE/'runtime',
                        *out.glob('*.c'), '-o', out/'bits.so'], check=True)
        lib = C.CDLL(str(out/'bits.so'))
        order(lib, 32, 0x7f800000, 0x7fc00000)
        order(lib, 64, 0x7ff0000000000000, 0x7ff8000000000000)
        rounding(lib)
        binary16(lib)
    print('IEEE order matched 144 pairs per precision. Ceiling and truncation matched 16,384 inputs each.')
    print('All binary16 encodings and both signs of each rounding boundary matched.')
