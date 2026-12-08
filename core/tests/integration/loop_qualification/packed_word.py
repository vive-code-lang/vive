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


def run(work, size, update, displaced):
    write = update == 'store'
    index = f'[origin + {size} * i]' if displaced else f'[{size} * i]'
    cell = ('data' if size == 1 else f'data.u{8*size}le') + index
    bits = size * 8
    lap = (f'last = seed.bits[{bits} * i, {bits}]\n    {cell} = last' if write else
           f'last = {cell} << ({bits} * i)\n    acc {update}= last')
    name = f'{size}_{ord(update[0])}_{int(displaced)}'
    src = work / (name + '.vive')
    src.write_text(f'''defaults word wrapping

fn packed {'edit data:mutbytes' if write else 'data:bytes'} origin first stop seed =>
  acc = seed
  last = 0
  for i in first..stop
    {lap}
  acc ^ last
''')
    out = src.with_suffix('.c')
    with out.open('w') as stream:
        subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', src, 'packed', 'vive_probe'],
                       stdout=stream, check=True)
    lib = src.with_suffix('.so')
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c17', '-O3', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', out, '-o', lib], check=True)
    fn = ctypes.CDLL(str(lib)).vive_probe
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
                            if update == '|':
                                seed |= last
                            elif update == '+':
                                seed = (seed + last) & MASK
                            else:
                                seed ^= last
                    assert (status, result.value, buf.raw) == (ok, (seed ^ last) if ok else 37, expected), (
                        size, update, length, origin, first, stop)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        for size in (1, 2, 4):
            for update in ('|', '^', '+', 'store'):
                for displaced in (False, True):
                    run(Path(tmp), size, update, displaced)
