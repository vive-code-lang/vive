"""Compare complete development sources, not agent performance or language acceptance."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import tiktoken


# Each proposed spelling is a single, explicitly scoped substitution. Never
# feed a global rewrite to the compiler or use it to edit an author's files.
FORWARD = '''record Input base limit:word derive copy forget
fn add(base limit:word):word => base + limit
pub fn main(limit:word):word
  packet := Input(3, 99)
  return add(..packet, limit: limit)?
'''
EDIT = '''fn bump(edit left right:word)
  left += 1
  right += 2
pub fn main(n:word):word
  a := n
  b := 0
  bump(edit a, edit b)?
  return a + b
'''
RECOVER = '''fn claim(n:word) -> id:word ! reason:word
  if n == 0
    reason = 7
    fail
  return n
pub fn main(n:word):word
  match try claim(n)
    err(code) => return code
    ok(id) => return id + 1
'''
UPDATE = '''fn step(x delta:word):word => x + delta
pub fn main(n:word):word
  x := n
  x = step(x, 1)?
  return x
'''
OFFSET = '''domain ByteOffset = 0..=word.max
domain CellIndex = 0..=word.max
fn fetch(src:bytes, pos:ByteOffset):word => src.u16be[@word(pos)?]
pub fn main(src:bytes, n:word):word
  return fetch(src, ByteOffset(n)?)?
'''
WIDTH = '''type Wide = u16
type Alias = Wide
fn high<T:integer>(x:T):T => T.max
fn relay<T:integer>(x:T):T => high<T>(x)?
pub fn main():word => word(relay<Alias>(0)?)?
'''
MAX = str(2**64 - 1)


def probe(vive, path, cases):
    for inputs, expected in cases:
        result = json.loads(subprocess.check_output(
            [vive, 'opt', 'probe', path, 'main', '--', *inputs], text=True))
        wanted = {'status': 'err' if expected is None else 'ok', 'result': expected}
        if not result['match'] or result['reference'] != wanted or result['native'] != wanted:
            raise ValueError(f'{path.name} {inputs}: expected {wanted}, got {result}')


def run(vive, path):
    encoders = [tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')]

    def tokens(text):
        return [len(encoding.encode_ordinary(text)) for encoding in encoders]

    report = {}
    for name, source, old, new, cases in [
        ('override', FORWARD, 'limit: limit', ':limit', [('4', 7), (MAX, None)]),
        ('modes', EDIT, 'edit left right:word', 'edit(left right:word)', [('4', 7), (MAX, None)]),
        ('recovery', RECOVER, 'match try claim(n)\n    err(code) => return code\n    ok(id) => return id + 1',
         'id := try claim(n)\n    else(code) => return code\n  return id + 1', [('0', 7), ('2', 3), (MAX, None)]),
        ('update', UPDATE, 'x = step(x, 1)?', 'x .= step(1)?', [('4', 5), (MAX, None)]),
    ]:
        if source.count(old) != 1:
            raise ValueError(name)
        candidate = source.replace(old, new)
        path.write_text(source)
        inputs = [([value], expected) for value, expected in cases]
        probe(vive, path, inputs)
        if name == 'update':
            path.write_text(candidate)
            probe(vive, path, inputs)
        report[name] = dict(control=tokens(source), candidate=tokens(candidate),
                            executed='both' if name == 'update' else 'control-only')

    path.write_text(OFFSET)
    probe(vive, path, [(['hex:99010203', '1'], 258), (['hex:99010203', '3'], None),
                       (['hex:99010203', MAX], None)])
    path.write_text(OFFSET.replace('ByteOffset(n)', 'CellIndex(n)'))
    wrong = subprocess.run([vive, 'check', path], capture_output=True, text=True)
    if wrong.returncode != 1 or not all(unit in wrong.stderr for unit in ('ByteOffset', 'CellIndex')):
        raise ValueError(f'expected unit mismatch: {wrong}')
    report['units'] = 'byte offset checked; cell argument rejected'
    for representation, expected in [('u16', 65535), ('u8', 255), ('i16', 32767)]:
        path.write_text(WIDTH.replace('u16', representation))
        probe(vive, path, [([], expected)])
        report[representation] = expected
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        print(json.dumps(run(args.vive, Path(tmp) / 'trial.vive'), indent=2))
