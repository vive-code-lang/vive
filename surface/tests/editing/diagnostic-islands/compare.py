# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Matched parse-reuse experiment; stdout is a JSON receipt, not a timing threshold."""
import argparse
import json
from pathlib import Path
import sys
import tempfile
from time import perf_counter_ns
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools import diagnostic_islands as observer, edit, native_frontend


# Keep the checked-in dependent fixture as the common seed. Put the leaf and
# caller on one line so trimming a masked UTF-8 declaration breaks positions.
def scaled(extra):
    seed = Path(__file__).with_name('dependent.vive').read_text(encoding='utf-8')
    seed = seed.replace('return n + (absent_leaf', '/* caf\u00e9 */ return n + (absent_leaf')
    seed = seed.replace('; }\npub caller', '; }\tpub caller')
    for i in range(extra):
        seed += f'pub extra_{i}(n:Count) -> Count {{ return n + 1; }}\n'
    return seed.replace('\n', '\r\n')


def point(source, offset):
    return [source.count('\n', 0, offset) + 1, offset - source.rfind('\n', 0, offset)]


def expectations(path, source, report, extra, leaf_error, caller_error, nominal_error):
    names = ['consume', 'caller', 'wrong', 'healthy', *(f'extra_{i}' for i in range(extra))]
    rows = report['declarations']
    assert list(row['function'] for row in rows) == names
    assert report['revision'] == edit.revision(source.encode()) and report['status'] == 'observed'
    assert report['core_admission'] == 'not-run' and report['profile'] == 'one-local-scalar-call'
    for name, row in zip(names, rows, strict=True):
        head = source.index('return ', source.index('pub ' + name + '('))
        coord = lambda token: point(source, source.index(token, head + len('return ')))
        assert row['return_site'] == point(source, head) and row['expected'] == 'Count', row
        token, code, ancestors = None, None, []
        if name == 'consume' and leaf_error:
            token, code = leaf_error, 'S_NAME'
            ancestors = [coord('+ ('), coord('+ 1)')]
        if name == 'wrong' and nominal_error:
            token, code = 'n;', 'S_TYPE'
        if name == 'caller':
            assert row['dependency'] == dict(callee='consume', call_site=coord('consume(n)'),
                                             status='blocked' if leaf_error else 'checked'), row
            assert row['check_status'] == ('not-run' if leaf_error else 'failed' if caller_error else 'passed'), row
            if leaf_error or caller_error:
                ancestors = [coord('+ ')]
            if caller_error:
                token, code = caller_error, 'S_NAME'
        else:
            assert 'dependency' not in row and 'check_status' not in row
        assert row['blocked_ancestors'] == ancestors, row
        d = row['diagnostic']
        if token is None:
            assert d is None, row
        else:
            assert d['code'] == code and d['source'] == path.name and [d['line'], d['column']] == coord(token), row
            assert (token if code == 'S_NAME' else 'Index') in d['message'], row
    assert report['ordinary'] == next((row['diagnostic'] for row in rows if row['diagnostic']), None)


def observed(path, revision, adapter, reuse):
    start = perf_counter_ns()
    report = observer.inspect(path, expected=revision, single_call=True, adapter=adapter, snapshot=reuse)
    elapsed = perf_counter_ns() - start
    return report, dict(wallNs=elapsed, **adapter.last_costs)


def refusal(path, **options):
    try:
        observer.inspect(path, **options)
    except native_frontend.Diagnostic as error:
        return error.record()
    except edit.EditError as error:
        return dict(code=error.code, message=str(error))
    raise AssertionError('expected rejection')


def controls(path, text, adapter):
    # Compare complete refusals to the independent native process, including
    # parser-owned source locations. The closed profile still refuses a call.
    for label, source, single, code in (
            ('default', text, False, 'E_DIAGNOSTIC_PROFILE'),
            ('import', text.replace('module dependent;', 'module dependent; import missing.unit as m;'), True,
             'E_DIAGNOSTIC_PROFILE'),
            ('two calls', text.replace('consume(n) + n', 'consume(n) + consume(n)'), True, 'E_DIAGNOSTIC_PROFILE'),
            ('recursive', text.replace('consume(n) + n', 'caller(n) + n'), True, 'E_DIAGNOSTIC_PROFILE'),
            ('missing callee', text.replace('consume(n) + n', 'absent(n) + n'), True, 'E_DIAGNOSTIC_PROFILE'),
            ('duplicate', text.replace('pub domain Index', 'pub domain Count'), True, 'S_DUPLICATE')):
        path.write_bytes(source.encode())
        reference = refusal(path, single_call=single)
        assert reference['code'] == code, (label, reference)
        for reuse in (False, True):
            assert refusal(path, single_call=single, adapter=adapter, snapshot=reuse) == reference, label

    closed = text.replace('consume(n) + n', 'n + n')
    path.write_bytes(closed.encode())
    reference = observer.inspect(path)
    assert reference['profile'] == 'closed-scalar-return-islands'
    assert observer.inspect(path, snapshot=True, adapter=adapter) == reference

    # A same-length live edit after checking the leaf cannot publish a report.
    # The next observation must see the new failed leaf, not the old success.
    healthy = text.replace('absent_leaf', 'n').replace('return n; }\r\npub healthy', 'return fallback; }\r\npub healthy')
    changed = healthy.replace('n + (n + 1)', 'n + (x + 1)')
    assert changed != healthy and len(healthy.encode()) == len(changed.encode())
    path.write_bytes(healthy.encode())
    previous = edit.revision(healthy.encode())
    real = adapter.request
    def concurrent(op, **fields):
        result = real(op, **fields)
        if op == 'select' and fields['names'] == ['consume']:
            path.write_bytes(changed.encode())
        return result
    with patch.object(adapter, 'request', concurrent):
        assert refusal(path, single_call=True, expected=previous, snapshot=True, adapter=adapter)['code'] == 'E_STALE'
    assert refusal(path, single_call=True, expected=previous, snapshot=True, adapter=adapter)['code'] == 'E_STALE'
    fresh = observer.inspect(path, single_call=True, snapshot=True, adapter=adapter)
    assert fresh == observer.inspect(path, single_call=True)
    assert fresh['revision'] != previous and fresh['declarations'][1]['check_status'] == 'not-run'


def compare(path, adapter, extra, rounds):
    text = scaled(extra)
    controls(path, text, adapter)
    fixed_leaf = text.replace('absent_leaf', 'n')
    healthy = fixed_leaf.replace('return n; }\r\npub healthy', 'return fallback; }\r\npub healthy')
    profiles = [('blocked', text, 'absent_leaf', None, True),
                ('changed', text.replace('absent_leaf', 'absent_edit'), 'absent_edit', None, True),
                ('failed', healthy.replace('consume(n) + n', 'consume(n) + absent_sibling'), None, 'absent_sibling', False),
                ('healthy', healthy, None, None, False)]
    samples = []
    for index, (label, source, leaf, caller, nominal) in enumerate(profiles):
        data = source.encode()
        path.write_bytes(data)
        revision = edit.revision(data)
        # Untimed third arm: the original observer talks to the real Surface
        # driver and never sees the study adapter's parsed or checked values.
        reference = observer.inspect(path, single_call=True, expected=revision)
        expectations(path, source, reference, extra, leaf, caller, nominal)
        n = 4 + extra
        isolated = n - int(leaf is not None)
        checks = 1 + isolated
        decls = (2 + n) + 3 * isolated + int(leaf is None)
        for r in range(-1, rounds):  # one unrecorded warm-up pair per input
            for reuse in ((False, True) if (index + r) % 2 == 0 else (True, False)):
                report, costs = observed(path, revision, adapter, reuse)
                assert report == reference, (label, reuse, report, reference)
                assert costs['checks'] == checks and costs['checkedDecls'] == decls, (label, costs)
                assert costs['parses'] == (1 if reuse else 2 + checks), costs
                assert (costs['parsedBytes'] == len(data)) if reuse else (costs['parsedBytes'] >= 2 * len(data)), costs
                if r >= 0:
                    samples.append(dict(case=label, revision=revision, sourceBytes=len(data), pair=r,
                                        arm='snapshot' if reuse else 'overlay', **costs))
        assert path.read_bytes() == data
    return dict(functions=4 + extra, domains=2, rounds=rounds, samples=samples,
                scope='one fresh observation; warm adapter; no startup, lowering, execution, or cross-revision reuse')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--adapter', type=Path, help='private adapter executable (default: lake env lean --run)')
    parser.add_argument('--surface-compiler', type=Path, help='independent production driver for the cold control')
    parser.add_argument('--extra-functions', type=int, default=20)
    parser.add_argument('--rounds', type=int, default=3)
    args = parser.parse_args()
    if not __debug__ or args.extra_functions < 1 or args.rounds < 1:
        parser.error('enable assertions and supply positive extra-functions and rounds')
    if args.surface_compiler:
        native_frontend.BINARY = args.surface_compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix='vive-island-study-') as directory, observer.study_adapter(args.adapter) as adapter:
        result = compare(Path(directory) / 'diagnostic.vive', adapter, args.extra_functions, args.rounds)
    print(json.dumps(result))


if __name__ == '__main__':
    main()
