"""Check that a returned loan comes from the declared static column."""
import ctypes as c
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import vive


SOURCE = '''record Item cost:word derive copy forget
fragment Price(place answer,syntax rows)
  static for (left,right) in rows
    get := fn({{{formal}}}:&Item) -> cell:&word@{lender}
      return &{read}.cost
    argument := Item(7)
    loan := get(&argument)
    let cost:word
    ref.word(cost,loan)
    drop(loan)
    answer = cost
pub fn probe() -> result:word
  first := Item(11)
  second := Item(13)
  expand Price(result,[(first,{other})])
'''


def native(source, cc):
    library = source.with_suffix(f'.{cc}.so')
    subprocess.run([cc, '-std=c11', '-O2', '-shared', '-fPIC', '-I', vive.runtime,
                    source, '-o', library], check=True)
    worker = c.CDLL(str(library)).vive_price
    worker.argtypes = [c.POINTER(c.c_uint64)]
    worker.restype = c.c_bool
    result = c.c_uint64()
    return result.value if worker(c.byref(result)) else 'refused'


def observe(path, other, formal, lender, read):
    case = dict(other=other, formal=formal, lender=lender, read=read)
    path.write_text(SOURCE.format(**case))
    # Only the formal sees the argument. The sibling keeps the caller's item,
    # even when both columns expand to the very same identifier.
    captured = {'left': 11, 'right': 11 if other == 'first' else 13}
    expected = 7 if lender == formal else captured[lender]
    export = subprocess.run([vive.compiler, 'export', path, 'probe', 'vive_price'], capture_output=True)
    if lender != read:
        expected = 'must derive'
    if export.returncode:
        error = export.stderr.decode()
        matches = lender != read and export.returncode == 1 and 'must derive' in error
        return dict(**case, expected=expected, exit=export.returncode, diagnostic=error, matches=matches)
    if lender != read:
        return dict(**case, expected=expected, exit=0, matches=False)
    unit = path.with_suffix('.c')
    unit.write_bytes(export.stdout)
    reply = json.loads(subprocess.check_output([vive.compiler, 'run', path, 'probe']))
    values = {'reference': reply['result'] if reply['status'] == 'ok' else reply['status']}
    for cc in ('clang', 'gcc'):
        values[cc] = native(unit, cc)
    return dict(**case, expected=expected, exit=0, observed=values,
                matches=all(value == expected for value in values.values()))


def main():
    columns = ('left', 'right')
    cases = product(('first', 'second'), columns, columns, columns)
    with TemporaryDirectory() as work:
        rows = [observe(Path(work) / f'case{i}.vive', *case) for i, case in enumerate(cases)]
    print(json.dumps(rows, indent=2))
    return 0 if all(row['matches'] for row in rows) else 1


if __name__ == '__main__':
    raise SystemExit(main())
