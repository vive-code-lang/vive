# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the stock Go posting bytes and independent wire controls through checked Surface."""
import argparse
import json
from pathlib import Path
import sys
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_tape import Case, Entry, check, observe


def cases():
    prefix = bytes.fromhex('642f892f892f892f06')
    end = b'\x00\x01/'
    rejected = (0, 0, 0, 0)

    def case(name, key, expected):
        return Case(name, key, (), expected, key)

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


def check_wheel(compiler, entry, work, cc):
    """Use the shipped compiler's Core interpreter rather than checkout-only Lean imports."""
    compiler = compiler.resolve(strict=True)
    source = HERE / 'source.vive'
    subprocess.run([compiler, 'surface', 'check', source], check=True)
    for mode in ('inline', 'shared'):
        program = work / (mode + '.vive')
        subprocess.run([compiler, 'surface', 'emit-core-export', source, '--entry', entry.name,
                        '--calls', mode, '--output', program], check=True)
        subprocess.run([compiler, 'check', program], check=True)
        for case in entry.cases:
            row = json.loads(subprocess.check_output([
                compiler, 'opt', 'inspect', program, 'surface_export', '--emit', 'reference',
                '--', 'hex:' + case.data.hex()]))
            if row != {'status': 'ok', 'result': list(case.words)}:
                raise ValueError((mode, case.name, row, case.words))
        unit = work / (mode + '.c')
        with unit.open('wb') as output:
            subprocess.run([compiler, 'export', program, 'surface_export', 'vive_byte_tape'],
                           stdout=output, check=True)
        for opt in ('O0', 'O3'):
            lib = work / (mode + opt + '.so')
            subprocess.run([cc, '-std=c11', '-' + opt, '-fPIC', '-shared', '-I', ROOT/'core/runtime',
                            unit, '-o', lib], check=True)
            observe(lib, entry, (mode, opt))
    print(f'wheel: {2 * len(entry.cases)} Reference, {4 * len(entry.cases)} native')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    driver = p.add_mutually_exclusive_group()
    driver.add_argument('--tools-core', type=Path, help='Core checkout containing built tools and Reference imports')
    driver.add_argument('--wheel-compiler', type=Path, help='Linux wheel libexec compiler matching the checkout runtime')
    p.add_argument('--lake', default='lake')
    p.add_argument('--cc')
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-posting-key-') as directory:
        entry = Entry('inspect', False, 4, list(cases()))
        if args.wheel_compiler:
            check_wheel(args.wheel_compiler, entry, Path(directory), args.cc or 'clang')
        else:
            check(HERE / 'source.vive', [entry], Path(directory), lake=args.lake,
                  cc=args.cc, tools_core=args.tools_core)


if __name__ == '__main__':
    main()
