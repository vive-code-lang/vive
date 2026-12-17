"""Exercise current Surface binding rules on an installed compiler, without draft conversion."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


TOP_LEVEL = '''static for ({columns}) in [(1, 2)]
  pub fn main():word => x
'''
TUPLE = '''pub fn main():word
  n := 0
  static for ({columns}) in [(1, 2)]
    n += x
  return n
'''
NESTED = '''pub fn main():word
  n := 0
  static for (x, _) in [(1, 9)]
    n += x
    static for (x, _, _) in [(2, 4, 8)]
      n = n * 10 + x
    n = n * 10 + x
  return n
'''
WIRE = '''type Cell = bytes<u16be>
pub fragment Read place src syntax layout place result
  result = src.{layout}[@1]
'''
RELAY = '''import "wire.vive" (Read)
type Cell = bytes<u16le>
pub fragment Forward place src syntax layout place result
  expand Read src layout result
'''
CLIENT = '''import "relay.vive" (Forward)
type Cell = bytes<u32be>
pub fn main(data:bytes):word
  result := 0
  expand Forward data Cell result
  return result
'''


PITCHED = '''import std.byte_translate (byte_lookup_rows)
pub fn main(src table:bytes):word
  dst:u8[8] := ..0
  if try invoke byte_lookup_rows(src, table, 2, 2, 2, 3, dst)
    return dst.u64be[0]
  return dst.u64be[0] | 0x8000000000000000
'''
HEAP = '''import std.binary_heap (heap_init, heap_push, heap_pop)
pub fn main(keys:bytes):word
  using heap := heap_init<word>(keys.len)
  for i in ..keys.len
    key := word(keys[i])
    heap_push(edit heap, move key)
  result := 0
  while try invoke heap_pop(edit heap, item)
    result = result * 10 + item
  return result
'''


GUARD_CLIENT = '''import "fees.vive" (Make)
instantiate Make Out {argument}
pub fn main():word => Out_A(0) +% Out_B(0)
'''


def guard_cases():
    for order, guard in [('first', 'n == goal * 2 && n > 0'), ('last', 'n > 0 && n == goal * 2')]:
        for edit, price, total in [('base', 9, 32), ('changed', 4, 27)]:
            supplier = f'''codes Fee = slot_A={price} slot_B=7
pub family Make name goal=1
  static for (side,n) in [(A,4),(B,2)]
    pub fn {{name}}_{{side}}(x:word) -> dst:word
      static if {guard}
        dst = word(Fee::slot_{{side}}) +% x +% 3
      static else
        dst = 20
'''
            yield f'active:{order}:{edit}', supplier, '(1+1)', total
            yield f'inactive:{order}:{edit}', supplier, '(1+0)', 30


def ordinal_cases():
    cells = 'type Cell_B = u8[6]\ntype Cell_C = u8[11]'
    for name, labels, layouts, expected in [
        ('single', 'B=2', 'type Cell_B = u8[6]', (6,)),
        ('pair', 'B=2 C=7', cells, (6, 11)),
        ('swap', 'B=7 C=2', cells, (11, 6)),
        ('rename', 'D=2 C=7', cells.replace('Cell_B', 'Cell_D'), (6, 11)),
    ]:
        supplier = f'''codes Labels = {labels}
{layouts}
pub fragment Size(place dst,static n)
  static for tag in Labels
    static if Labels::{{tag}} == n
      dst = sizeof<Cell_{{tag}}>()
'''
        for n, size in zip((2, 7), expected):
            yield f'ordinal:{name}:{n}', supplier, n, size


def check(vive, work):
    source = work / 'client.vive'
    observations = {}

    def probe(name, arguments, expected):
        data = json.loads(subprocess.check_output([vive, 'opt', 'probe', source, 'main', '--', *arguments]))
        want = {'status': 'err' if expected is None else 'ok', 'result': expected}
        observations[name] = {'expected': want, 'reference': data['reference'], 'native': data['native'],
                              'passed': data['match'] is True and data['reference'] == data['native'] == want}

    for scope, template in [('module', TOP_LEVEL), ('body', TUPLE)]:
        for columns, diagnostic in [('x, x', 'duplicate'), ('x, `x`', 'duplicate'),
                                    ('x, {x}', "found '{'"), ('x, {y}', "found '{'")]:
            source.write_text(template.format(columns=columns))
            run = subprocess.run([vive, 'check', source], capture_output=True, text=True)
            observations[f'{scope}:{columns}'] = dict(
                exit=run.returncode, diagnostic=run.stderr.replace(str(source), source.name),
                passed=run.returncode == 1 and diagnostic in run.stderr.lower())
        source.write_text(template.format(columns='x, y'))
        probe(scope + ':distinct', [], 1)
    source.write_text('static for (_, _, x) in [(1, 2, 3)]\n  pub fn main():word => x\n')
    probe('module:discards', [], 3)
    source.write_text(NESTED)
    probe('nested-shadow-and-discards', [], 121)
    (work / 'wire.vive').write_text(WIRE)
    (work / 'relay.vive').write_text(RELAY)
    source.write_text(CLIENT)
    # Distinguish all three issuers and a mistaken cell index at the same time.
    probe('caller-layout', ['hex:990102030405060708'], 0x01020304)
    probe('short-caller-layout', ['hex:99010203'], None)
    source.write_text(CLIENT.replace('u32be', 'u32le'))
    probe('changed-caller-layout', ['hex:990102030405060708'], 0x04030201)
    for name, supplier, argument, expected in guard_cases():
        (work / 'fees.vive').write_text(supplier)
        source.write_text(GUARD_CLIENT.format(argument=argument))
        probe('guard:' + name, [], expected)
    for argument, operator in [('1+1', '+'), ('0||true', '||')]:
        source.write_text(GUARD_CLIENT.format(argument=argument))
        run = subprocess.run([vive, 'check', source], capture_output=True, text=True)
        observations['guard:ungrouped:' + operator] = dict(
            exit=run.returncode, diagnostic=run.stderr.replace(str(work), '.'),
            passed=run.returncode == 1 and 'S_SYNTAX' in run.stderr and f"'{operator}'" in run.stderr)
    for name, supplier, n, expected in ordinal_cases():
        (work / 'sizes.vive').write_text(supplier)
        source.write_text(f'''import "sizes.vive" (Size)
pub fn main()->dst:word
  expand Size(dst,{n})
''')
        probe(name, [], expected)
    # Observe SDK behavior, not the particular fragments used to implement it.
    source.write_text(PITCHED)
    indices = 'hex:0201ff0304'
    table = bytes(range(256)) * 2
    probe('sdk:pitched', [indices, 'hex:' + table.hex()], 0x0405020306070809)
    probe('sdk:short-table', [indices, 'hex:' + table[:8].hex()], 0x8405020306070000)
    source.write_text(HEAP)
    probe('sdk:heap', ['hex:03010805020904'], 9854321)
    return observations


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        results = check(args.vive, Path(directory))
    print(json.dumps(dict(version=subprocess.check_output([args.vive, '--version'], text=True).strip(),
                          results=results), indent=2))
    raise SystemExit(int(not all(row['passed'] for row in results.values())))
