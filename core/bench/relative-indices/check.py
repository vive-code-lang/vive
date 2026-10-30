"""Compare checked swaps across wrapped offsets and joined control flow with a four-cell model."""
import argparse
import ctypes
import itertools
import os
import subprocess
import tempfile
from pathlib import Path

BENCH = Path(__file__).resolve().parent
CORE = BENCH.parents[1]
MASK = (1 << 64) - 1


def expected(base, count, i, j, alternate):
    cells = [1, 2, 3, 4]
    left, right = (i, j) if alternate else ((base + i) & MASK, (base + j) & MASK)
    accepted = (alternate or max(i, j) < count) and max(left, right) < len(cells)
    if accepted:
        cells[left], cells[right] = cells[right], cells[left]
    result = int(accepted)
    for value in reversed(cells):
        result = 5 * result + value
    return result


def check(compiler):
    word = ctypes.c_uint64
    with tempfile.TemporaryDirectory() as scratch:
        source = Path(scratch) / 'exchange.c'
        library = source.with_suffix('.so')
        with source.open('w') as stream:
            subprocess.run([compiler, 'export', BENCH/'exchange.vive', 'exchange_words', 'vive_relative_words'],
                           env=dict(os.environ, VIVE_STDLIB=str(CORE/'std')), stdout=stream, check=True)
        subprocess.run([os.environ.get('CC', 'clang'), '-O3', '-shared', '-fPIC', '-I', CORE/'runtime',
                        source, '-o', library], check=True)
        swap = ctypes.CDLL(str(library)).vive_relative_words
        swap.argtypes = [word] * 5 + [ctypes.POINTER(word)]
        swap.restype = ctypes.c_bool
        indices = (0, 1, 2, 3, 4, MASK)
        cases = itertools.product((0, 1, 3, 4, MASK - 1, MASK), (0, 1, 2, 4, 7, MASK),
                                  indices, indices, (0, 1))
        total = 0
        for args in cases:
            result = word()
            assert swap(*args, ctypes.byref(result)) and result.value == expected(*args), args
            total += 1
        print(f'{total} Clang exchanges matched the status and order of all four cells.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('nativeC', type=Path)
    check(parser.parse_args().nativeC)
