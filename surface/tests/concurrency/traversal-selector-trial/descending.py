#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check whether a literal store can implement DefraDB's actual descending byte encoder."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REV = '76e33a06a85d4e5108a59f2aac92070df70e51de'
ENC = 'crates/storage/src/encoding/'
PREFIX = bytes.fromhex('a50007')


def run(*argv, input=None, status=0):
    p = subprocess.run(argv, input=input, text=True, capture_output=True, timeout=60)
    if p.returncode != status:
        raise ValueError((argv, p.returncode, p.stdout, p.stderr))
    return p.stderr if status else p.stdout


def producer(repo):
    def source(path):
        return run('git', '-C', repo, 'show', f'{REV}:{ENC}{path}')
    # Compile the pinned production functions verbatim. Omit the decoder and
    # unrelated storage dependencies; all constants come from the same tree.
    src = source('bytes.rs')
    body = src[src.index('fn ones_complement('):src.index('/// Encode a string in ascending order')]
    names = {'BYTES_MARKER', 'BYTES_DESC_MARKER', 'ESCAPE', 'ESCAPED_00', 'ESCAPED_TERM'}
    constants = dict(re.findall(r'const (\w+): u8 = ([^;]+);', source('mod.rs')))
    return '\n'.join(f'const {key}: u8 = {constants[key]};' for key in sorted(names)) + '\n' + body


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--rust-source', required=True, type=Path, help='Git checkout containing the pinned Rust revision')
    ap.add_argument('--candidate', required=True, type=Path, help='current opt-in Surface driver')
    ap.add_argument('--rustc', default='rustc')
    args = ap.parse_args()
    cases = [(b'', 'fffe'), (b'\0', 'ff00fffe'), (b'\xff', '00fffe'),
             (bytes.fromhex('0041ff'), 'ff00be00fffe'), (bytes(range(256)), None)]
    with tempfile.TemporaryDirectory(prefix='vive-descending-') as tmp:
        out = Path(tmp)
        harness = '''
fn main() {
    for s in std::env::args().skip(1) {
        let data: Vec<u8> = (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap()).collect();
        for f in [encode_bytes_ascending, encode_bytes_descending] {
            for x in f(vec![165,0,7], &data) { print!("{x:02x}"); } println!();
        }
    }
}'''
        src, exe = out / 'stock.rs', out / 'stock'
        src.write_text(producer(args.rust_source) + harness)
        run(args.rustc, '--edition=2021', src, '-o', exe)
        lines = run(exe, *(data.hex() for data, _ in cases)).splitlines()
        for (data, golden), (asc, desc) in zip(cases, zip(lines[::2], lines[1::2], strict=True), strict=True):
            a, d = bytes.fromhex(asc), bytes.fromhex(desc)
            expected = bytes.fromhex(golden) if golden is not None else bytes.fromhex('ff00') + bytes(range(254,-1,-1)) + bytes.fromhex('fffe')
            if a[:4] != PREFIX + b'\x06' or d != PREFIX + b'\x07' + expected:
                raise ValueError(('stock encoding', data, a, d))
            if bytes(255-x for x in a[4:]) != expected or len(set(expected)) < 2:
                raise ValueError('expected a nonconstant byte complement on the exact encoded tail')
        # Empty input alone disproves every literal: its 00 01 terminator must
        # become ff fe. Check the real compiler refuses this ordinary callback
        # as a selector, rather than assuming refusal from the Rust counterexample.
        text = (HERE / 'window.vive').read_text().replace('cell[0]=173;', 'cell[0]=Index(cell[0]) ^ 255;')
        site = 'traverse data with mark;'
        path = out / 'complement.vive'
        path.write_text(text.replace(site, ''))
        run(args.candidate, 'emit-core-export', path, '--entry', 'single', '--output', out / 'single.vive')
        path.write_text(text)
        why = json.loads(run(args.candidate, 'check', path, '--experimental-one-join', status=2))['diagnostic']
        (line, statement), = ((i, s) for i, s in enumerate(text.splitlines(), 1) if site in s)
        if (why['code'], why['line'], why['column']) != ('S_TRAVERSAL', line, statement.index('mark') + 1) or 'storing one literal byte' not in why['message']:
            raise ValueError(why)
    print('5 stock ascending/descending pairs; empty terminator rules out all 256 literal stores; ordinary callback exported, selector refused at mark')


if __name__ == '__main__':
    main()
