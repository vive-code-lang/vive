# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay a direct-Core pair caller against the actual emitted Surface posting decoder."""
import argparse
import ctypes as c
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
Word = c.c_uint64
BytePtr = c.POINTER(c.c_uint8)


class Case(NamedTuple):
    name: str
    left: bytes
    right: bytes
    expected: tuple[int, int, int]


def cases():
    different = (2, 0, 0)
    bad_left, bad_right = (3, 0, 0), (4, 0, 0)
    receipt = ROOT / 'docs/vive/results/defradb-current-postings-20261211.json'
    stock = {row['label']: bytes.fromhex(row['posting_key_hex'])
             for row in json.loads(receipt.read_bytes())['active_postings']['second-stop']}
    yield Case('stock-after-other', stock['after'], stock['other'], different)
    yield Case('stock-other-self', stock['other'], stock['other'], (1, 2, 2))

    # Select physical keys by the independent API document ID, not the shared label.
    history = json.loads((receipt.parent / 'defradb-duplicate-label-20261211.json').read_bytes())
    ids = [r['_docID'] for r in sorted(history['reads']['both-indexed'], key=lambda r: r['seq'])]
    def for_id(stage, ident):
        row, = (r for r in history['active_postings'][stage] if r['doc_id'] == ident)
        return bytes.fromhex(row['posting_key_hex'])
    original, sibling = (for_id('first-stop', ident) for ident in ids)
    updated, survivor = (for_id('second-stop', ident) for ident in ids)
    yield Case('stock-before-shared', original, sibling, (1, 1, 2))
    yield Case('stock-before-shared-reversed', sibling, original, (1, 2, 1))
    yield Case('stock-after-split', updated, survivor, different)
    yield Case('stock-original-moved', original, updated, different)
    yield Case('stock-sibling-survived', sibling, survivor, (1, 2, 2))

    # Remaining operands are synthetic, with explicit wire labels and canonical ID suffixes.
    def key(encoded_label, id_hex):
        return bytes.fromhex('642f892f892f892f06') + encoded_label + b'\0\x01/' + bytes.fromhex(id_hex)

    label = b'\xff/\0\xff\x80'  # ff, slash, escaped NUL, 80
    max_id = (1 << 64) - 1
    left, right = key(label, 'f70100'), key(label, 'fdffffffffffffffff')
    yield Case('duplicate-label', left, right, (1, 256, max_id))
    yield Case('duplicate-reversed', right, left, (1, max_id, 256))
    yield Case('empty-labels', key(b'', '89'), key(b'', '8a'), (1, 1, 2))
    yield Case('different-last-octet', left, key(label[:-1] + b'\x81', 'f70100'), different)
    yield Case('different-nul-position', left, key(b'\xff\0\xff/\x80', 'f70100'), different)
    short = key(label[:-1], 'f70100')
    yield Case('left-longer', left, short, different)
    yield Case('right-longer', short, left, different)
    for name, invalid in [('empty', b''), ('truncated-id', right[:-1]),
                          ('truncated-escape', left[:12]), ('bad-escape', key(b'\0\x02', '89'))]:
        yield Case(name + '-left', invalid, right, bad_left)
        yield Case(name + '-right', left, invalid, bad_right)
    yield Case('both-rejected', right[:-1], b'', bad_left)


def reference(compiler, program, case):
    row = json.loads(subprocess.check_output([
        compiler, 'opt', 'inspect', program, 'posting_pair', '--emit', 'reference', '--',
        'hex:' + case.left.hex(), 'hex:' + case.right.hex()]))
    if row != {'status': 'ok', 'result': list(case.expected)}:
        raise ValueError((program.name, case.name, 'Reference', row, case.expected))


def guarded(data):
    before = b'\xde\xad' + data + b'\xba\xbe'
    buf = (c.c_uint8 * len(before)).from_buffer_copy(before)
    return buf, c.cast(c.byref(buf, 2), BytePtr), before


def native(library, rows):
    call = c.CDLL(str(library)).vive_posting_pair
    call.restype = c.c_bool
    call.argtypes = [BytePtr, c.c_size_t, BytePtr, c.c_size_t, *([c.POINTER(Word)] * 3)]
    for row in rows:
        lbuf, lp, lbefore = guarded(row.left)
        rbuf, rp, rbefore = guarded(row.right)
        words = [Word(0xdeadcafe + i) for i in range(3)]
        ok = call(lp, len(row.left), rp, len(row.right), *(c.byref(w) for w in words))
        result = tuple(w.value for w in words)
        if not ok or result != row.expected:
            raise ValueError((library.name, row.name, 'native', ok, result, row.expected))
        if bytes(lbuf) != lbefore or bytes(rbuf) != rbefore:
            raise ValueError((library.name, row.name, 'input or canary changed'))


def observe(compiler, cc, program, rows):
    subprocess.run([compiler, 'check', program], check=True)
    for row in rows:
        reference(compiler, program, row)
    unit = program.with_suffix('.c')
    with unit.open('wb') as out:
        subprocess.run([compiler, 'export', program, 'posting_pair', 'vive_posting_pair'],
                       stdout=out, check=True)
    for opt in ('O0', 'O3'):
        lib = program.with_suffix('.' + opt + '.so')
        subprocess.run([cc, '-std=c11', '-' + opt, '-shared', '-fPIC', '-I', ROOT / 'core/runtime',
                        unit, '-o', lib], check=True)
        native(lib, rows)


def replay(compiler, cc, work):
    rows = list(cases())
    caller = (HERE / 'compare.vive').read_text()
    # For each admitted mutant, observe its specific false answer on a real test case.
    variants = [('pair', caller, rows)]
    for name, instruction, replacement, witness, wrong in [
        ('length-only', '  set pos 9', '  jump same', 'different-last-octet', (1, 256, 256)),
        ('drop-right-id', '  set right_id rdoc', '  set right_id ldoc', 'duplicate-label', (1, 256, 256)),
    ]:
        case = next(row for row in rows if row.name == witness)
        if caller.count(instruction + '\n') != 1 or case.expected == wrong:
            raise ValueError(f'invalid mutant control: {name}')
        variants.append((name, caller.replace(instruction + '\n', replacement + '\n'),
                         [case._replace(expected=wrong)]))

    source = HERE.parent / 'source.vive'
    subprocess.run([compiler, 'surface', 'check', source], check=True)
    # Imported Surface module filenames must match the declared module names.
    shutil.copyfile(source, work / 'posting_key.vive')
    (work / 'std').mkdir()
    shutil.copyfile(ROOT / 'surface/std/bytes.vive', work / 'std/bytes.vive')
    provider = ['--core-library', ROOT / 'core/std/byte_order.vive']
    client = work / 'posting_pair.vive'
    shutil.copyfile(HERE.parent / client.name, client)
    subprocess.run([compiler, 'surface', 'check', client, *provider], check=True)
    # Translate the independent Core protocol to the named sum's declaration order.
    tags = {1: 3, 2: 2, 3: 0, 4: 1}
    surface_rows = [r._replace(expected=(tags[r.expected[0]], *r.expected[1:])) for r in rows]
    for mode in ('inline', 'shared'):
        decoder = work / f'{mode}-decoder.vive'
        subprocess.run([compiler, 'surface', 'emit-core-export', source, '--entry', 'inspect',
                        '--calls', mode, '--output', decoder], check=True)
        emitted = decoder.read_text()
        for name, body, probes in variants:
            program = work / f'{mode}-{name}.vive'
            program.write_text(emitted + '\n' + body)
            observe(compiler, cc, program, probes)
        authored = work / f'{mode}-surface.vive'
        subprocess.run([compiler, 'surface', 'emit-core-export', client, '--entry', 'compare',
                        '--export-name', 'posting_pair', '--calls', mode, *provider, '--output', authored], check=True)
        observe(compiler, cc, authored, surface_rows)
    print(f'{len(rows)} pairs per caller: {len(rows)*2} Reference, {len(rows)*4} native each; '
          '2 distinct mutants distinguished: 4 Reference, 8 native witnesses')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wheel-compiler', required=True, type=Path)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-posting-pair-') as directory:
        replay(args.wheel_compiler.resolve(strict=True), args.cc, Path(directory))
