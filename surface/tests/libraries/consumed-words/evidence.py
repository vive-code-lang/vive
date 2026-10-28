"""Retain and independently check the frozen consumed-word observations."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def expected(case):
    value = case['expected']
    return dict(inputs=case['inputs'], ok=value['status'] == 'returned',
                words=value.get('words', []), fault=None)


def validate(record):
    corpus = json.loads((HERE.parent / 'writeback/cases.json').read_text())
    assert record['status'] == 'passed' and record['freeze'] == 'a1f42e43'
    assert record['reference_count'] == 192 and record['native_count'] == 576
    labels = {f'{mode}-{strategy}-{entry}' for mode in ('ok', 'err', 'both')
              for strategy in ('inline', 'shared') for entry in corpus['dimensions']}
    assert set(record['groups']) == labels
    for label, group in record['groups'].items():
        entry = label.split('-')[-1]
        wanted = [expected(c) for c in corpus['cases'] if c['entry'] == entry]
        assert group['reference'] == wanted
        assert set(group['native']) == {'O0', 'O2', 'sanitized'}
        assert all(actual == wanted for actual in group['native'].values())
    val = json.loads((HERE / 'val-cases.json').read_text())
    wanted = list(map(expected, val['cases']))
    assert record['explicit_val_control']['reference'] == wanted
    assert set(record['explicit_val_control']['native']) == {'O0', 'O2', 'sanitized'}
    assert all(actual == wanted for actual in record['explicit_val_control']['native'].values())
    controls = {c['id']: c for c in record['controls']}
    assert len(controls) == len(record['controls']) == 6
    for strategy in ('inline', 'shared'):
        bypass = controls[strategy + '-bypass-copy']
        guards = controls[strategy + '-missing-payload-guards']
        for control, wanted in (
            (bypass, [dict(inputs=[1, flag], ok=True, words=[flag, 0, 3], fault=None)
                      for flag in (0, 1)]),
            (guards, [dict(inputs=[3, 2], ok=True, words=[1, 3, 32], fault=None)]),
        ):
            assert control['admitted'] is True and control['detected'] is True
            assert control['reference'] == control['native'] == wanted
        alias = controls[strategy + '-alias']
        assert alias['rejected'] is True
        assert 'requires a verified read-only scalar parameter' in alias['diagnostic']
        assert "'pair.left' may write back" in alias['diagnostic']
    commands = {c['label']: c for c in record['commands']}
    assert len(commands) == len(record['commands'])
    for label, receipt in commands.items():
        assert receipt['exit_code'] == (1 if label in ('inline-alias', 'shared-alias') else 0)
        assert receipt['stderr_bytes'] == len(receipt['stderr'].encode())
    for label in labels | {'val'}:
        assert commands[label + '-sanitized']['stderr'] == ''
        assert commands[label + '-sanitized-compile']['exit_code'] == 0
        assert commands[label + '-sanitized-export']['exit_code'] == 0


def expand(record):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'$ref'}:
                return visit(record['pool'][value['$ref']])
            return {key: visit(item) for key, item in value.items()}
        if isinstance(value, list):
            return [visit(item) for item in value]
        return value
    return visit(record['records'])


def retain(raw, replay=False):
    def read(name):
        return json.loads((raw / name).read_text())
    if replay:
        records = dict(qualified={cc: read(f'reconciled-{cc}/result.json') for cc in ('clang', 'gcc')})
    else:
        records = dict(
            baseline_failed=read('baseline/baseline.json'),
            baseline_corrected=read('baseline-corrected/baseline.json'),
            baseline_d38=read('baseline-d38/baseline.json'),
            retaining={cc: read(f'retaining-{cc}.json') for cc in ('clang', 'gcc')},
            first_attempts={cc: read(f'after-{cc}/result.json') for cc in ('clang', 'gcc')},
            selection_failures={cc: read(f'corrected-{cc}/result.json') for cc in ('clang', 'gcc')},
            qualified={cc: read(f'qualified-{cc}/result.json') for cc in ('clang', 'gcc')})
    if not replay:
        assert records['baseline_failed']['status'] == 'failed'
    for name in (() if replay else ('baseline_corrected', 'baseline_d38')):
        baseline = records[name]
        assert baseline['status'] == 'passed' and set(baseline['providers']) == {'ok', 'err', 'both'}
        for mode, provider in baseline['providers'].items():
            proc = next(p for p in provider['interface']['procedures'] if p['name'] == 'rewrite')
            word = next(f for f in proc['formals'] if f['name'] == 'n')
            assert tuple(word[k] for k in ('entry', 'ok', 'err')) == (True, mode == 'err', mode == 'ok')
            assert 'each input word must remain present on both exits' in provider['refusal']
    for cc in ('clang', 'gcc'):
        if not replay:
            failed = records['first_attempts'][cc]
            assert failed['status'] == 'failed' and len(failed['groups']) == 18
            assert 'inline-bypass-copy-reference-admit' in failed['error']
            assert records['selection_failures'][cc]['status'] == 'failed'
            assert records['selection_failures'][cc]['error'] == 'StopIteration()'
        validate(records['qualified'][cc])

    def normalize(value):
        if isinstance(value, dict):
            result = {key: normalize(item) for key, item in value.items()}
            # A normalized diagnostic has a different byte length. Preserve the
            # actual byte measurement separately rather than silently changing it.
            if 'stderr_bytes' in result:
                result['raw_stderr_bytes'] = value['stderr_bytes']
                result['stderr_bytes'] = len(result['stderr'].encode())
            return result
        if isinstance(value, list):
            return [normalize(item) for item in value]
        if isinstance(value, str):
            return value.replace(str(ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake'), '$LAKE').replace(str(raw), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
        return value
    normalized = normalize(records)
    pool, seen = {}, {}
    def compress(value):
        if isinstance(value, dict):
            value = {key: compress(item) for key, item in value.items()}
        elif isinstance(value, list):
            value = [compress(item) for item in value]
        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
        if isinstance(value, (dict, list, str)) and len(key) > 500:
            if key not in seen:
                ref = 'value-' + str(len(pool)); seen[key] = ref; pool[ref] = value
            return {'$ref': seen[key]}
        return value
    result = dict(schema_version=1, records=compress(normalized), pool=pool,
        provenance='Original execution pins, observations, failures, command receipts and diagnostics retained. Local path prefixes normalized, actual stderr byte lengths preserved separately. Repeated structures pooled reversibly. Generated Core/C and binaries remain local build artifacts. Retention is not a new execution or binary attestation.')
    assert expand(result) == normalized
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.check:
        for record in expand(json.loads(args.check.read_text()))['qualified'].values():
            validate(record)
        print('PASS: both compilers match the frozen observations and controls')
    else:
        assert args.raw and args.output
        args.output.write_text(json.dumps(retain(args.raw.resolve(), args.replay), indent=2) + '\n')


if __name__ == '__main__':
    main()
