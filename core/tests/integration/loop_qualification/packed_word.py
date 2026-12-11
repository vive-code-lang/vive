"""Compare packed field loops against independent, checked little-endian laps."""
import ctypes
import os
import random
import subprocess
import tempfile
from pathlib import Path

CORE = Path(__file__).resolve().parents[3]
WORD = ctypes.c_uint64
MASK = (1 << 64) - 1
rng = random.Random(664)


def check(image, size, layout, update, displaced):
    suffix = 'shifted' if displaced else 'direct'
    fn = getattr(image, f'vive_{update}_{layout}_{suffix}')
    bits = size * 8
    write = update == 'store'
    fn.argtypes = (ctypes.c_void_p, ctypes.c_size_t, WORD, WORD, WORD, WORD, ctypes.POINTER(WORD))
    fn.restype = ctypes.c_bool
    for length in range(66):
        for first in range(9):
            origins = (0, 1, (-first * size) & MASK) if displaced else (0,)
            for origin in origins:
                fit = max(0, length - ((origin + first * size) & MASK)) // size
                for stop in {first, first + fit, first + fit + 1}:
                    seed = rng.getrandbits(64)
                    # Place the view one byte inside its backing allocation.
                    expected = bytearray(rng.randbytes(length + 2))
                    buf = ctypes.create_string_buffer(bytes(expected), length + 2)
                    result = WORD(37)
                    status = fn(ctypes.byref(buf, 1), length, origin, first, stop, seed, ctypes.byref(result))
                    last, ok = 0, True
                    for i in range(first, stop):
                        pos = (origin + size * i) & MASK
                        if pos + size > length:
                            ok = False
                            break
                        at = slice(1 + pos, 1 + pos + size)
                        shift = (8 * size * i) % 64
                        if write:
                            last = (seed >> shift) & ((1 << bits) - 1)
                            expected[at] = last.to_bytes(size, 'little')
                        else:
                            last = int.from_bytes(expected[at], 'little') << shift
                            if update == 'or':
                                seed |= last
                            elif update == 'sum':
                                seed = (seed + last) & MASK
                            else:
                                seed ^= last
                    assert (status, result.value, buf.raw) == (ok, (seed ^ last) if ok else 37, expected), (
                        size, update, length, origin, first, stop)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        source = Path(__file__).with_suffix('.vive')
        subprocess.run([CORE / '.lake/build/bin/nativeC', 'export-many', source, out,
                        '--public-prefix', 'vive_'], check=True)
        lib = out / 'packed.so'
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c17', '-O3', '-shared', '-fPIC',
                        '-I', CORE / 'runtime', *sorted(out.glob('*.c')), '-o', lib], check=True)
        image = ctypes.CDLL(str(lib))
        for size, layout in [(1, 'u8'), (2, 'u16le'), (4, 'u32le')]:
            for update in ('or', 'xor', 'sum', 'store'):
                for displaced in (False, True):
                    check(image, size, layout, update, displaced)
