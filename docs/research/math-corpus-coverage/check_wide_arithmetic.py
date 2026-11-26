#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check explicit unsigned products and separate signed intermediate semantics."""
import ctypes as c
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from check_experiments import CORE, ROOT, command

UNSIGNED = CORE / 'tests/integration/integers/wide-boundary.vive'
SIGNED = ROOT / 'surface/tests/numeric/signed/wide-boundary.vive'
MAX = (1 << 64) - 1
MIN = -(1 << 63)
SENTINEL = 0xA1B2C3D4E5F67890
PAD = 173

# Independent expected high/low halves include a carried product that still fits.
PRODUCTS = (
    (0, MAX, 0, 0), (7, 9, 0, 63), (MAX, 1, 0, MAX),
    ((1 << 32) + 1, (1 << 32) - 1, 0, MAX),
    (1 << 32, 1 << 32, 1, 0), (1 << 63, 2, 1, 0), (MAX, MAX, MAX - 1, 1),
)
SIGNED_CASES = {
    'narrow_cancel': [(-3, -3), (0, 0), (1, None), (3, None)],
    'exact_cancel': [(-3, -3), (0, 0), (1, 1), (3, 3)],
    'wider_step': [(-3, 0), (1, 4), (3, 6)],
    'minimum_cancel': [(MIN, None), (MIN + 1, MIN + 1), (0, 0)],
}
MULTIBYTE = 0x0102030405060708
PUBLICATIONS = [
    (7, 9, 8, bytes.fromhex('3f00000000000000')),
    (MULTIBYTE, 1, 8, bytes.fromhex('0807060504030201')),
    (MAX, MAX, 8, None), (7, 9, 7, None), (0, MAX, 8, bytes(8)),
]


@dataclass(frozen=True)
class Case:
    entry: str
    inputs: tuple[int, ...]
    outputs: tuple[int, ...] | None
    capacity: int | None = None
    destination: bytes | None = None


def reference(lean, program, cases):
    rows = [dict(entry=x.entry, inputs=x.inputs, publish=x.capacity) for x in cases]
    raw = command(lean, '--run', '--', 'tests/integration/integers/WideBoundary.lean', program,
                  stdin=json.dumps(rows) + '\n')
    for case, row in zip(cases, map(json.loads, raw.splitlines()), strict=True):
        expected = dict(ok=case.outputs is not None, words=list(case.outputs or ()), fault=None,
                        destination=list(case.destination) if case.destination is not None else None)
        assert row == expected, (case, row, expected)


def export(lean, program, entry, directory):
    path = directory / (entry + '.c')
    unit = command(lean, '--run', '--', 'NativeMain.lean', 'export', program, entry, 'vive_wide_' + entry)
    path.write_text(unit)
    return path


def build(path, opt, portable=False):
    image = path.with_name(path.stem + opt + ('-portable' if portable else '') + '.so')
    extra = ['-U__SIZEOF_INT128__'] if portable else []
    if portable:
        preprocessed = command('clang', '-E', '-P', '-I', CORE / 'runtime', *extra, path)
        helper = preprocessed.split('vv_word_product(uint64_t a, uint64_t b) {', 1)[1].split('\n}', 1)[0]
        assert 'const uint64_t al = (uint32_t)a' in helper and '__uint128_t' not in helper
        assert 'const vv_product_words product = vv_word_product(' in preprocessed
    start = time.perf_counter_ns()
    command('clang', '-std=c11', '-Werror', opt, '-fPIC', '-shared', '-Wl,-z,defs',
            '-I', CORE / 'runtime', *extra, path, '-o', image)
    return c.CDLL(str(image)), image.stat().st_size, (time.perf_counter_ns() - start) // 1_000_000


def word_call(fn, cases, n):
    out = c.c_uint64
    fn.argtypes = [c.c_uint64] * len(cases[0].inputs) + [c.POINTER(out)] * n
    fn.restype = c.c_bool
    for case in cases:
        outputs = [out(SENTINEL) for _ in range(n)]
        ok = fn(*case.inputs, *(c.byref(x) for x in outputs))
        observed = tuple(x.value & MAX for x in outputs)
        assert (ok, observed) == (case.outputs is not None,
                                  case.outputs if case.outputs is not None else (SENTINEL,) * n), case
    if n == 2:
        shared = out(SENTINEL)
        assert not fn(7, 9, c.byref(shared), c.byref(shared))
        assert shared.value == SENTINEL


def publish_call(fn, cases):
    fn.argtypes = [c.c_void_p, c.c_size_t, c.c_void_p, c.c_size_t, c.c_uint64]
    fn.restype = c.c_bool
    for case in cases:
        a, b = case.inputs
        initial = b'\x85' + a.to_bytes(8, 'little') + b'\xfe'
        src = c.create_string_buffer(initial)
        dst = c.create_string_buffer(b'\x85' + bytes([PAD]) * case.capacity + b'\xfe')
        src_view, dst_view = c.byref(src, 1), c.byref(dst, 1)
        assert fn(src_view, 8, dst_view, case.capacity, b) == (case.outputs is not None), case
        assert src.raw == initial + b'\0' and dst.raw == b'\x85' + case.destination + b'\xfe\0', case
    # The maintained export must reject input/output overlap before publication.
    backing = c.create_string_buffer(b'\x85' + (7).to_bytes(8, 'little') + bytes([PAD])*8 + b'\xfe')
    before = backing.raw
    assert not fn(c.byref(backing, 1), 8, c.byref(backing, 5), 8, 9)
    assert backing.raw == before


def verify(lean, work):
    unsigned = {
        'full_product': [Case('full_product', (a,b), (hi,lo)) for a,b,hi,lo in PRODUCTS],
        **{name: [Case(name, (a,b), (lo,) if hi == 0 else None) for a,b,hi,lo in PRODUCTS]
           for name in ('narrow_product', 'from_full_product')},
        'publish_product': [Case('publish_product', (a,b), () if out is not None else None, size,
                                 out if out is not None else bytes([PAD])*size)
                            for a,b,size,out in PUBLICATIONS],
    }
    reference(lean, UNSIGNED, [row for group in unsigned.values() for row in group])
    for entry, cases in unsigned.items():
        path = export(lean, UNSIGNED, entry, work)
        modes = [('-O0', False), ('-O2', False)]
        if entry == 'full_product':
            assert 'vv_word_product(' in path.read_text()
            modes.append(('-O2', True))
        for opt, portable in modes:
            image, size, ms = build(path, opt, portable)
            fn = getattr(image, 'vive_wide_' + entry)
            if entry == 'publish_product':
                publish_call(fn, cases)
            else:
                word_call(fn, cases, 2 if entry == 'full_product' else 1)
            print(f'{entry}: {opt} portable={portable} linked_bytes={size} compile_link_ms={ms}')

    def wire(value):
        return value if abs(value) < 1 << 53 else str(value)

    for entry, cases in SIGNED_CASES.items():
        for x, want in cases:
            result = subprocess.run([lean, '--run', '--', 'SurfaceMain.lean', 'run', SIGNED,
                                     '--entry', entry, '--inputs', json.dumps([wire(x)])], cwd=CORE,
                                    text=True, capture_output=True, timeout=30)
            expected = {'status': 'trap'} if want is None else {'status': 'ok', 'value': wire(want)}
            assert result.returncode == (1 if want is None else 0) and json.loads(result.stdout) == expected, (
                entry, x, result.returncode, result.stdout, result.stderr)
        ir = work / (entry + '.vive')
        command(lean, '--run', '--', 'SurfaceMain.lean', 'emit-core-export', SIGNED,
                '--entry', entry, '--export-name', entry, '--output', ir)
        physical = [Case(entry, (x & MAX,), None if want is None else (want & MAX,)) for x,want in cases]
        reference(lean, ir, physical)
        path = export(lean, ir, entry, work)
        for opt in ('-O0', '-O2'):
            image, _, _ = build(path, opt)
            word_call(getattr(image, 'vive_wide_' + entry), physical, 1)
    print('Wide arithmetic: 26 unsigned Reference, 64 unsigned native (includes 5 overlap refusals), '
          '14 Surface, 14 lowered signed Reference and 28 signed native decisions')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 check_wide_arithmetic.py LEAN (assertions enabled)')
    with tempfile.TemporaryDirectory(prefix='vive-wide-arithmetic-') as directory:
        verify(Path(sys.argv[1]).resolve(), Path(directory))
