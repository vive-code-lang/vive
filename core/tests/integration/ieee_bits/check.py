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

if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for module in ('ieee_order', 'float_int'):
            subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', CORE/'std'/f'{module}.vive',
                            out, '--public-prefix', 'vive_'], check=True)
        subprocess.run([os.getenv('CC', 'cc'), '-shared', '-fPIC', '-O2', '-I', CORE/'runtime',
                        *out.glob('*.c'), '-o', out/'bits.so'], check=True)
        lib = C.CDLL(str(out/'bits.so'))
        order(lib, 32, 0x7f800000, 0x7fc00000)
        order(lib, 64, 0x7ff0000000000000, 0x7ff8000000000000)
        rounding(lib)
    print('IEEE order matched 144 pairs per precision. Ceiling and truncation matched 16,384 inputs each.')
