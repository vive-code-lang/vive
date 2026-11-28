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

DEPENDENT = Path(__file__).with_name('dependent.vive').read_text(encoding='utf-8')

SOURCE = ('module demo;\r\n'
          'pub domain Count = 0..9;\r\n'
          'pub domain Index = 0..9;\r\n'
          'pub wrong(n:Index,fallback:Count) -> Count { /* café */ return n; }\t'
          'pub broken(n:Count) -> Count { return (n + /* café */ missing) + n; }\r\n'
          'pub healthy(n:Count) -> Count { return n; }\r\n')


def coordinate(text, marker, prefix=''):
    offset = text.index(marker) + len(prefix)
    return [text.count('\n', 0, offset) + 1, offset - text.rfind('\n', 0, offset)]


def failure(path, expected, *, single_call=False):
    try:
        diagnostic_islands.inspect(path, single_call=single_call)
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


def dependent(path):
    missing = 'absent_leaf'
    wrong = 'Count { return n; }\npub healthy'
    nominal_fix = 'Count { return fallback; }\npub healthy'
    fixed_leaf = DEPENDENT.replace(missing, 'n')
    fixed_nominal = DEPENDENT.replace(wrong, nominal_fix)
    fixed_both = fixed_leaf.replace(wrong, nominal_fix)
    active = dict(callee='consume', call_site=coordinate(DEPENDENT, 'consume(n) +'), status='checked')
    initial_rows = None
    for label, source, codes, blocked in (
            ('base', DEPENDENT, ['S_NAME', None, 'S_TYPE', None], True),
            ('unrelated edit', DEPENDENT.replace('healthy(n:Count) -> Count { return n;',
                                                 'healthy(n:Count) -> Count { return 1;'),
             ['S_NAME', None, 'S_TYPE', None], True),
            ('leaf first', fixed_leaf, [None, None, 'S_TYPE', None], False),
            ('nominal first', fixed_nominal, ['S_NAME', None, None, None], True),
            ('both fixed', fixed_both, [None, None, None, None], False)):
        before = source.encode('utf-8')
        path.write_bytes(before)
        report = diagnostic_islands.inspect(path, single_call=True)
        assert report['profile'] == 'one-local-scalar-call' and report['core_admission'] == 'not-run'
        rows = report['declarations']
        assert [row['function'] for row in rows] == ['consume', 'caller', 'wrong', 'healthy']
        errors = [row['diagnostic'] for row in rows]
        assert [error and error['code'] for error in errors] == codes, (label, errors)
        assert report['ordinary'] == next((error for error in errors if error), None), report
        assert rows[1]['dependency'] == {**active, 'status': 'blocked' if blocked else 'checked'}
        assert rows[1]['blocked_ancestors'] == ([coordinate(source, ') + n;', ') ')] if blocked else [])
        assert rows[1]['check_status'] == ('not-run' if blocked else 'passed'), rows[1]
        assert all('dependency' not in rows[i] for i in (0, 2, 3))
        for index, marker, prefix in ((0, missing, ''), (2, 'return n; }\npub healthy', 'return ')):
            if (error := errors[index]) is not None:
                assert [error['line'], error['column']] == coordinate(source, marker, prefix), error
        if label == 'base':
            initial_rows = rows
        if label == 'unrelated edit':
            assert rows[:3] == initial_rows[:3], rows
        assert path.read_bytes() == before

    for n, expected in ((-1, -2), (1, 4), (2, None)):
        observation = native_frontend.request('run', path=str(path), entry='caller', inputs=[n])['observation']
        assert observation == (dict(status='trap') if expected is None else dict(status='ok', value=expected))

    # A latent caller failure is not guessed while the callee is broken. After
    # the callee passes, the real call-plus-leaf overlay must report that error.
    for source, want in ((fixed_nominal, None), (fixed_both, 'S_TYPE')):
        path.write_text(source.replace('caller(n:Count) -> Count', 'caller(n:Count) -> Index'), encoding='utf-8')
        report = diagnostic_islands.inspect(path, single_call=True)
        caller = report['declarations'][1]
        got = caller['diagnostic']
        assert (got and got['code']) == want, caller
        assert caller['dependency']['status'] == ('blocked' if want is None else 'checked'), caller
        assert caller['check_status'] == ('not-run' if want is None else 'failed'), caller
        if want:
            assert report['ordinary'] == got, report

    for repair, diagnostic in (('consume(n)', None), ('consume(n) + absent_sibling', 'S_NAME')):
        for source, blocked in ((fixed_nominal, True), (fixed_both, False)):
            path.write_text(source.replace('consume(n) + n', repair), encoding='utf-8')
            report = diagnostic_islands.inspect(path, single_call=True)
            caller = report['declarations'][1]
            expected_status = 'not-run' if blocked else 'failed' if diagnostic else 'passed'
            assert caller['check_status'] == expected_status, caller
            got = caller['diagnostic']
            assert (got and got['code']) == (None if blocked else diagnostic), caller
            if repair == 'consume(n)':
                assert not caller['blocked_ancestors'], caller
            if got:
                assert report['ordinary'] == got, report

    # Retain both original bodies when a caller parameter shadows a masked
    # function. Change the real file after the leaf check, without changing
    # its byte count, and observe the exact original caller overlay anyway.
    lines = fixed_both.splitlines(keepends=True)
    head, leaf, caller, unrelated, shadowed = ''.join(lines[:3]), *lines[3:]
    caller = caller.replace('caller(n:Count)', 'caller(n:Count,healthy:Count)').replace(' + n;', ' + healthy;')
    before = head + leaf + shadowed + caller + unrelated
    expected_overlay = head + leaf + (' ' * (len(shadowed)-1) + '\n') + caller + (' ' * (len(unrelated)-1) + '\n')
    path.write_text(before, encoding='utf-8')
    real_request = native_frontend.request
    caller_checks = []
    changed = False

    def replace_after_leaf(operation, **fields):
        nonlocal changed
        result = real_request(operation, **fields)
        if operation == 'check':
            overlay = fields['files'][path.name]
            if leaf in overlay and caller not in overlay and not changed:
                path.write_text(before.replace('n + (n + 1)', 'n + (n + 2)'), encoding='utf-8')
                changed = True
            if overlay != before and caller in overlay:
                caller_checks.append(overlay)
        return result

    with patch.object(native_frontend, 'request', new=replace_after_leaf):
        failure(path, 'E_STALE', single_call=True)
    assert changed and caller_checks == [expected_overlay], caller_checks

    path.write_text(DEPENDENT, encoding='utf-8')
    failure(path, 'E_DIAGNOSTIC_PROFILE')
    for source in (
            DEPENDENT.replace('consume(n) + n', 'external(n) + n'),
            DEPENDENT.replace('consume(n) + n', 'caller(n) + n'),
            DEPENDENT.replace(missing, 'healthy(n)'),
            DEPENDENT.replace('healthy(n:Count) -> Count { return n;', 'healthy(n:Count) -> Count { return consume(n);'),
            DEPENDENT.replace('caller(n:Count)', 'caller(n:Count,consume:Count)'),
            DEPENDENT.replace('consume(n) + n', 'consume(n+1) + n'),
            DEPENDENT.replace('consume(n:Count)', 'consume(n:Count,q:Count)')):
        path.write_text(source, encoding='utf-8')
        failure(path, 'E_DIAGNOSTIC_PROFILE', single_call=True)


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
    path.write_text(DEPENDENT, encoding='utf-8')
    dependent_cli = subprocess.run([*args, '--single-call'], text=True, capture_output=True, timeout=20, cwd=ROOT)
    assert dependent_cli.returncode == 0, dependent_cli.stderr
    assert json.loads(dependent_cli.stdout)['declarations'][1]['dependency']['status'] == 'blocked'
    assert path.read_bytes() == DEPENDENT.encode('utf-8')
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
        dependent(path)
        good, refused = cli(path, options.surface_compiler)
    print(f'Diagnostic islands: two independent errors, four repair/stability variants, five profile fences, '
          f'parser duplicate and stale refusals, opposing disk/overlay controls; CLI exits {good}/{refused}')
    print('Single local call: five dependency variants, latent caller errors after repair, '
          'exact overlay and stale control, three runtime observations and seven profile fences; CLI exit 0')


if __name__ == '__main__':
    main()
