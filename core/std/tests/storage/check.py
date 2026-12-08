"""Exercise signed layouts, rooted row windows and cursor transactions."""
import ctypes as C
from itertools import product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = Path(os.environ.get('VIVE_CORE', HERE.parents[2]))
SOURCE = HERE / 'rows.vive'
WORD = C.c_uint64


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


def fields(values):
    return ','.join(map(str, values)) or '-'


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
    subprocess.run([CORE / '.lake/build/bin/nativeC', 'export-many', SOURCE, work,
                    'paint', 'vive_paint', 'cursors', 'vive_cursors',
                    'positions', 'vive_positions'], check=True)
    so = work / 'storage.so'
    subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-std=c11', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', *work.glob('*.c'), '-o', so], check=True)
    native = C.CDLL(str(so))
    view = [C.c_void_p, C.c_size_t]
    native.vive_paint.argtypes = view * 2 + [WORD] * 6
    native.vive_cursors.argtypes = view
    native.vive_paint.restype = native.vive_cursors.restype = C.c_bool
    native.vive_positions.argtypes = view * 2 + [WORD]
    native.vive_positions.restype = C.c_bool
    row = C.create_string_buffer(4)
    assert not native.vive_positions(bytes([3, 5]), 2, row, 4, 100)
    assert int.from_bytes(row.raw, 'little') == 103
    records = [f'positions 3,5 0,0,0,0 100 0 {fields(row.raw)}']
    src, dst = bytes(range(12)), b'\xa5' * 11
    for dims in layouts():
        buf = C.create_string_buffer(dst, len(dst))
        expected, after = paint(src, dst, *dims)
        ok = native.vive_paint(src, len(src), buf, len(dst), *dims)
        assert (ok, buf.raw) == (expected, after), dims
        words = fields(WORD(n).value for n in dims)
        records.append(f'paint {fields(src)} {fields(dst)} {words} {int(expected)} {fields(after)}')
    for length in [3, 4]:
        data = bytes.fromhex('81 a5 ef 42')[:length]
        buf = C.create_string_buffer(data, length)
        assert native.vive_cursors(buf, length) == (length == 4) and buf.raw == data
        records.append(f'cursors _ {fields(data)} _ {int(length == 4)} {fields(data)}')
    cases = work / 'cases'
    cases.write_text('\n'.join(records))
    print(f'Native matched {len(records)} borrowed storage cases.')
    subprocess.run(['lake', 'env', 'lean', '--run', 'tests/integration/ByteFrames.lean',
                    SOURCE, cases], cwd=CORE, check=True)


if __name__ == '__main__':
    with TemporaryDirectory() as scratch:
        check_envelopes(Path(scratch) / 'envelopes')
        check(Path(scratch))
