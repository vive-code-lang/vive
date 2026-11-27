# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent expectations for the bounded closed-return diagnostic study."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools import diagnostic_islands, edit, native_frontend

SOURCE = ('module demo;\r\n'
          'pub domain Count = 0..9;\r\n'
          'pub domain Index = 0..9;\r\n'
          'pub wrong(n:Index,fallback:Count) -> Count { /* café */ return n; }\t'
          'pub broken(n:Count) -> Count { return (n + /* café */ missing) + n; }\r\n'
          'pub healthy(n:Count) -> Count { return n; }\r\n')


def coordinate(text, marker, prefix=''):
    offset = text.index(marker) + len(prefix)
    return [text.count('\n', 0, offset) + 1, offset - text.rfind('\n', 0, offset)]


def failure(path, expected):
    try:
        diagnostic_islands.inspect(path)
    except (edit.EditError, native_frontend.Diagnostic) as error:
        assert error.code == expected, (error.code, expected, str(error))
    else:
        raise AssertionError(f'expected {expected}')


def cases(path):
    before = SOURCE.encode('utf-8')
    path.write_bytes(before)
    initial = diagnostic_islands.inspect(path)
    assert path.read_bytes() == before and initial['core_admission'] == 'not-run'
    wrong, broken, healthy = initial['declarations']
    assert [row['function'] for row in (wrong, broken, healthy)] == ['wrong', 'broken', 'healthy']
    assert healthy['diagnostic'] is None and not healthy['blocked_ancestors'], healthy
    assert initial['ordinary'] == wrong['diagnostic'], initial
    assert wrong['expected'] == broken['expected'] == 'Count'
    for row, code, loc, text in (
            (wrong, 'S_TYPE', coordinate(SOURCE, 'return n; }\t', 'return '), 'Index'),
            (broken, 'S_NAME', coordinate(SOURCE, 'missing'), 'missing')):
        diagnostic = row['diagnostic']
        assert diagnostic['code'] == code and [diagnostic['line'], diagnostic['column']] == loc, row
        assert text in diagnostic['message'], row
    assert wrong['return_site'] == coordinate(SOURCE, 'return n; }\t')
    assert broken['return_site'] == coordinate(SOURCE, 'return (n +')
    assert not wrong['blocked_ancestors'], wrong
    assert broken['blocked_ancestors'] == [coordinate(SOURCE, ') + n;', ') '),
                                           coordinate(SOURCE, '(n +', '(n ')], broken

    for name, source, expected in (
            ('unrelated edit', SOURCE.replace('healthy(n:Count) -> Count { return n;',
                                              'healthy(n:Count) -> Count { return 1;'), (True, True)),
            ('fix nominal first', SOURCE.replace('/* café */ return n;', '/* café */ return fallback;'),
             (False, True)),
            ('fix missing first', SOURCE.replace('/* café */ missing', '/* café */ n'), (True, False)),
            ('fix both', SOURCE.replace('/* café */ return n;', '/* café */ return fallback;')
                               .replace('/* café */ missing', '/* café */ n'), (False, False))):
        path.write_bytes(source.encode('utf-8'))
        got = diagnostic_islands.inspect(path)
        first, second, third = got['declarations']
        assert [bool(row['diagnostic']) for row in (first, second, third)] == [*expected, False], (name, got)
        assert got['ordinary'] == (first['diagnostic'] or second['diagnostic']), (name, got)
        if name == 'unrelated edit':
            assert [first, second] == [wrong, broken], (name, got)
        if name == 'fix missing first':
            assert first == wrong, (name, got)

    for source in (
            SOURCE.replace('module demo;', 'module demo; import absent.file as other;'),
            SOURCE.replace('/* café */ return n;', '/* café */ return wrong(n,fallback);'),
            SOURCE.replace('return (n + /* café */ missing) + n;', 'return healthy(n);'),
            SOURCE.replace('return (n + /* café */ missing) + n;', 'return healthy;'),
            SOURCE.replace('pub healthy(n:Count) -> Count', 'healthy(n:Count)')):
        path.write_bytes(source.encode('utf-8'))
        failure(path, 'E_DIAGNOSTIC_PROFILE')
    path.write_bytes(SOURCE.replace('pub domain Index = 0..9;',
                                    'pub domain Count = 0..9;').encode('utf-8'))
    failure(path, 'S_DUPLICATE')

    # A disk-only implementation would produce the opposite result for both calls.
    valid = 'module capture; pub read(n:Bool) -> Bool { return n; }'
    invalid = valid.replace('return n;', 'return absent;')
    path.write_text(valid, encoding='utf-8')
    assert diagnostic_islands.ordinary(path, invalid)['code'] == 'S_NAME'
    path.write_text(invalid, encoding='utf-8')
    assert diagnostic_islands.ordinary(path, valid) is None

    path.write_bytes(before)
    real_request = native_frontend.request
    changed = False

    def concurrent(operation, **fields):
        nonlocal changed
        if operation == 'check' and not changed:
            path.write_bytes(before + b'// changed during the captured check\r\n')
            changed = True
        return real_request(operation, **fields)

    with patch.object(native_frontend, 'request', new=concurrent):
        failure(path, 'E_STALE')
    assert changed


def cli(path, executable):
    path.write_bytes(SOURCE.encode('utf-8'))
    before = path.read_bytes()
    args = [sys.executable, '-B', '-m', 'surface.tools.diagnostic_islands', str(path)]
    # Use the normal command when the native driver is installed at its standard path.
    if executable is not None:
        args = [sys.executable, '-B', '-c',
                'import sys; from pathlib import Path; from surface.tools import diagnostic_islands as d; '
                'd.native_frontend.BINARY=Path(sys.argv.pop(1)); raise SystemExit(d.main())',
                str(executable), str(path)]
    passed = subprocess.run(args, text=True, capture_output=True, timeout=20, cwd=ROOT)
    assert passed.returncode == 0, passed.stderr
    row = json.loads(passed.stdout)
    assert {r['diagnostic']['code'] for r in row['declarations'] if r['diagnostic']} == {'S_NAME', 'S_TYPE'}
    stale = subprocess.run([*args, '--expect', 'wrong-revision'], text=True, capture_output=True, timeout=20, cwd=ROOT)
    assert stale.returncode == 2 and json.loads(stale.stderr)['code'] == 'E_STALE', stale
    assert path.read_bytes() == before
    return passed.returncode, stale.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--surface-compiler', type=Path)
    options = parser.parse_args()
    if not __debug__:
        parser.error('assertions must be enabled')
    if options.surface_compiler is not None:
        native_frontend.BINARY = options.surface_compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix='vive-diagnostic-islands-') as directory:
        path = Path(directory) / 'diagnostic.vive'
        cases(path)
        good, refused = cli(path, options.surface_compiler)
    print(f'Diagnostic islands: two independent errors, four repair/stability variants, five profile fences, '
          f'parser duplicate and stale refusals, opposing disk/overlay controls; CLI exits {good}/{refused}')


if __name__ == '__main__':
    main()
