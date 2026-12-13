"""Exercise signed layouts, rooted row windows and cursor transactions."""
import ctypes as C
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = Path(os.environ.get('VIVE_CORE', HERE.parents[2]))
SOURCE = HERE / 'rows.vive'
WORD = C.c_uint64

sys.path.insert(0, str(HERE.parents[3]))
from core.tests.integration.reference_cases import Frame, check_native, load_frame_image


def layouts():
    yield from product([0, 3, 8], [-4, 0, 1, 4], [0, 2], [0, 2, 4], [0, 1, 3], [0, 2, 3])
    yield from product([0, 8, 2**64 - 1], [-2**63, 2**62], [0, 1], [0, 1], [1, 5, 2**64 - 1], [0, 1])


def paint(src, dst, origin, pitch, width, readable, rows, y):
    if width > readable or y >= rows:
        return False, dst
    if readable:
        for start in [origin, origin + pitch * (rows - 1)]:
            if start < 0 or start + readable > min(len(src), len(dst)):
                return False, dst
    if not width:
        return True, dst
    start = origin + pitch * y
    value = src[start + readable - 1]
    return True, dst[:start] + bytes([value]) * width + dst[start + width:]


def check_envelopes(work):
    work.mkdir()
    subprocess.run([CORE / '.lake/build/bin/nativeC', 'export-many', SOURCE, work,
                    'last_word', 'vive_last_word', 'last_i64', 'vive_last_i64',
                    'affine_slot_count', 'vive_affine_slot_count',
                    'byte_rows_within', 'vive_byte_rows_within',
                    'byte_layout_envelope', 'vive_byte_layout_envelope',
                    'layout_sample', 'vive_layout_sample'], check=True)
    test = work / 'layouts'
    subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-std=c11', '-I', CORE / 'runtime',
                    '-I', work, HERE / 'layouts.c', *work.glob('*.c'), '-o', test], check=True)
    subprocess.run([test], check=True)


def check(work):
    frames = [Frame('positions', (bytes([3, 5]),), bytes(4), (100,), False, (103).to_bytes(4, 'little'))]
    src, dst = bytes(range(12)), b'\xa5' * 11
    for dims in layouts():
        expected, after = paint(src, dst, *dims)
        words = tuple(WORD(n).value for n in dims)
        frames.append(Frame('paint', (src,), dst, words, expected, after))
    # A partial pattern restarts on each row, even with negative pitch.
    for start, pitch, image in [(6, -3, b'abaabaaba..'), (0, 4, b'aba.aba.aba'), (6, -2, None)]:
        target = b'.' * 11
        words = (start, WORD(pitch).value, 3, 3)
        frames.append(Frame('byte_fill_rows', (b'ab',), target, words, image is not None,
                            target if image is None else image))
    for length in [3, 4]:
        data = bytes.fromhex('81 a5 ef 42')[:length]
        frames.append(Frame('cursors', (), data, (), length == 4, data))
    native = load_frame_image(CORE, os.environ.get('CC', 'cc'), work, SOURCE, frames, 'vive_', ['-O2'])
    check_native(native, 'vive_', frames)
    print(f'Native matched {len(frames)} borrowed storage cases.')


if __name__ == '__main__':
    with TemporaryDirectory() as scratch:
        check_envelopes(Path(scratch) / 'envelopes')
        check(Path(scratch))
