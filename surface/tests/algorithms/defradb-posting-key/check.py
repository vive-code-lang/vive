# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay posting keys, duplicate labels and two deliberately incorrect Core callers."""
import argparse
import ctypes as c
import json
import os
from pathlib import Path
import shutil
import sys
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.view_clients import libraries, routes, run

Word = c.c_uint64
BytePtr = c.POINTER(c.c_uint8)


class Case(NamedTuple):
    name: str
    inputs: tuple[bytes, ...]
    expected: tuple[int, ...]


def cases():
    prefix = bytes.fromhex('642f892f892f892f06')
    end = b'\x00\x01/'
    rejected = (0, 0, 0, 0)

    def case(name, key, expected):
        return Case(name, (key,), expected)

    # The labels and document roles come from the independent logical history.
    # Physical IDs are engine-local and distinct from the Rust key encoding.
    saved = json.loads((ROOT / 'docs/vive/results/defradb-current-postings-20261211.json').read_bytes())
    for stage, expected in [('first-stop', [('before', 1)]), ('second-stop', [('after', 1), ('other', 2)])]:
        for row, (label, doc) in zip(saved['active_postings'][stage], expected, strict=True):
            key = bytes.fromhex(row['posting_key_hex'])
            if key[9:9 + len(label)] != label.encode('ascii'):
                raise ValueError(f'{stage}: independent label differs')
            yield case(label, key, (1, 9 + len(label), len(label), doc))

    for name, label, logical_len in [('empty', b'', 0), ('delimiter', b'/', 1),
                                      ('nul-and-slash', b'A\x00\xff/B', 4), ('octets', b'\xff\xff', 2)]:
        yield case(name, prefix + label + end + b'\xf5', (1, 9 + len(label), logical_len, 109))
    # Literal Go ascending encodings across every payload width, not the Rust codec.
    ids = [('89', 1), ('f5', 109), ('f66e', 110), ('f6ff', 255), ('f70100', 256),
           ('f8010203', 0x010203), ('f901020304', 0x01020304), ('fa0102030405', 0x0102030405),
           ('fb010203040506', 0x010203040506), ('fc01020304050607', 0x01020304050607),
           ('fd0123456789abcdef', 0x0123456789abcdef), ('fdffffffffffffffff', 2**64 - 1)]
    for encoded, doc in ids:
        yield case('id-' + encoded, prefix + b'x' + end + bytes.fromhex(encoded), (1, 10, 1, doc))
    longest = prefix + b'x\x00\xff/' + end + bytes.fromhex(ids[-1][0])
    for i in range(len(longest)):
        yield case(f'truncated-{i}', longest[:i], rejected)
    for i in range(len(prefix)):
        key = bytearray(longest)
        key[i] ^= 1
        yield case(f'wrong-prefix-{i}', bytes(key), rejected)
    for invalid in ('00', '88', 'f6', 'f600', 'f66d', 'f700ff', '8900', 'f66e00', 'fe', 'ff'):
        yield case('invalid-id-' + invalid, prefix + b'x' + end + bytes.fromhex(invalid), rejected)
    for invalid in (b'x\x00\x02' + end + b'\x89', b'x\x00\x01:\x89', b'x\x00\xff/\x89'):
        yield case('invalid-field-' + invalid.hex(), prefix + invalid, rejected)


def pairs():
    def pair(name, left, right, expected):
        return Case(name, (left, right), expected)

    different = (2, 0, 0)
    bad_left, bad_right = (3, 0, 0), (4, 0, 0)
    receipt = ROOT / 'docs/vive/results/defradb-current-postings-20261211.json'
    stock = {row['label']: bytes.fromhex(row['posting_key_hex'])
             for row in json.loads(receipt.read_bytes())['active_postings']['second-stop']}
    yield pair('stock-after-other', stock['after'], stock['other'], different)
    yield pair('stock-other-self', stock['other'], stock['other'], (1, 2, 2))

    # Select physical keys by the independent API document ID, not the shared label.
    history = json.loads((receipt.parent / 'defradb-duplicate-label-20261211.json').read_bytes())
    ids = [r['_docID'] for r in sorted(history['reads']['both-indexed'], key=lambda r: r['seq'])]
    def for_id(stage, ident):
        row, = (r for r in history['active_postings'][stage] if r['doc_id'] == ident)
        return bytes.fromhex(row['posting_key_hex'])
    original, sibling = (for_id('first-stop', ident) for ident in ids)
    updated, survivor = (for_id('second-stop', ident) for ident in ids)
    yield pair('stock-before-shared', original, sibling, (1, 1, 2))
    yield pair('stock-before-shared-reversed', sibling, original, (1, 2, 1))
    yield pair('stock-after-split', updated, survivor, different)
    yield pair('stock-original-moved', original, updated, different)
    yield pair('stock-sibling-survived', sibling, survivor, (1, 2, 2))

    # Remaining operands are synthetic, with explicit wire labels and canonical ID suffixes.
    def key(encoded_label, id_hex):
        return bytes.fromhex('642f892f892f892f06') + encoded_label + b'\0\x01/' + bytes.fromhex(id_hex)

    label = b'\xff/\0\xff\x80'  # ff, slash, escaped NUL, 80
    max_id = (1 << 64) - 1
    left, right = key(label, 'f70100'), key(label, 'fdffffffffffffffff')
    yield pair('duplicate-label', left, right, (1, 256, max_id))
    yield pair('duplicate-reversed', right, left, (1, max_id, 256))
    yield pair('empty-labels', key(b'', '89'), key(b'', '8a'), (1, 1, 2))
    yield pair('different-last-octet', left, key(label[:-1] + b'\x81', 'f70100'), different)
    yield pair('different-nul-position', left, key(b'\xff\0\xff/\x80', 'f70100'), different)
    short = key(label[:-1], 'f70100')
    yield pair('left-longer', left, short, different)
    yield pair('right-longer', short, left, different)
    for name, invalid in [('empty', b''), ('truncated-id', right[:-1]),
                          ('truncated-escape', left[:12]), ('bad-escape', key(b'\0\x02', '89'))]:
        yield pair(name + '-left', invalid, right, bad_left)
        yield pair(name + '-right', left, invalid, bad_right)
    yield pair('both-rejected', right[:-1], b'', bad_left)


def guarded(data):
    before = b'\xde\xad' + data + b'\xba\xbe'
    buf = (c.c_uint8 * len(before)).from_buffer_copy(before)
    return buf, c.cast(c.byref(buf, 2), BytePtr), before


def native(library, entry, rows):
    call = getattr(c.CDLL(str(library)), 'vive_' + entry)
    call.restype = c.c_bool
    call.argtypes = [BytePtr, c.c_size_t] * len(rows[0].inputs) + [c.POINTER(Word)] * len(rows[0].expected)
    for row in rows:
        regions = [guarded(data) for data in row.inputs]
        args = [arg for data, (_, ptr, _) in zip(row.inputs, regions) for arg in (ptr, len(data))]
        words = [Word(0xdeadcafe + i) for i in range(len(row.expected))]
        ok = call(*args, *(c.byref(w) for w in words))
        result = tuple(w.value for w in words)
        if not ok or result != row.expected:
            raise ValueError((library, row.name, ok, result, row.expected))
        if any(bytes(buf) != before for buf, _, before in regions):
            raise ValueError((library, row.name, 'input or canary changed'))


def clients(project):
    (project / 'pairs').mkdir(parents=True)
    for name in ('source.vive', 'posting_pair.vive', 'words.vive', 'pairs/compare.vive'):
        shutil.copyfile(HERE / name, project / name)
    words = project / 'words.vive'
    yield 'keys', words, 'key_fields', list(cases())
    rows = list(pairs())
    tags = {1: 3, 2: 2, 3: 0, 4: 1}
    translated = [r._replace(expected=(tags[r.expected[0]], *r.expected[1:])) for r in rows]
    yield 'surface', words, 'pair_fields', translated
    worker = project / 'pairs/compare.vive'
    yield 'core', worker, 'posting_pair', rows
    caller = worker.read_text()
    for name, instruction, replacement, witness, wrong in [
        ('length-only', '  set pos 9', '  jump same', 'different-last-octet', (1, 256, 256)),
        ('drop-right-id', '  set right_id rdoc', '  set right_id ldoc', 'duplicate-label', (1, 256, 256)),
    ]:
        case = next(row for row in rows if row.name == witness)
        if caller.count(instruction + '\n') != 1 or case.expected == wrong:
            raise ValueError(f'invalid mutant control: {name}')
        mutant = worker.with_name(name + '.vive')
        mutant.write_text(caller.replace(instruction + '\n', replacement + '\n'))
        yield name, mutant, 'posting_pair', [case._replace(expected=wrong)]


def replay(work, cc, driver, core):
    def execute(argv):
        return run(argv, cwd=work)

    report = dict(revision=run(['git', 'rev-parse', 'HEAD']).strip(),
                  toolchain=execute([*driver, '--version']).strip(), clients={})
    for name, source, entry, rows in clients(work / 'project'):
        directory = work / name
        directory.mkdir()
        trials = report['clients'][name] = {}
        for route, program, names in routes(source, [entry], directory, core, execute, driver=driver):
            for row in rows:
                inputs = ['hex:' + data.hex() for data in row.inputs]
                actual = json.loads(execute([*driver, 'run', program, names[entry], *inputs]))
                if actual != {'status': 'ok', 'result': list(row.expected)}:
                    raise ValueError((name, route, row.name, actual, row.expected))
            trials[route] = dict(reference=len(rows))
            for opt, lib in libraries(program, names, directory / route, cc, core, execute, driver=driver):
                native(lib, entry, rows)
                trials[route][opt] = len(rows)
        print(f'{name} passed {len(rows)} per route', flush=True)
    (work / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new directory for generated programs and the report')
    parser.add_argument('--installed', action='store_true', help='use the wheel installed in this Python')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    if args.installed:
        import vive
        replay(work, args.cc, [sys.executable, '-I', '-m', 'vive'], vive.runtime.parent)
    else:
        replay(work, args.cc, [ROOT / 'vive'], ROOT / 'core')
