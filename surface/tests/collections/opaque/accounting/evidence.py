"""Validate and reversibly retain the matched resource-client receiver."""
import argparse
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def corpus():
    spec = importlib.util.spec_from_file_location('reuse_receiver', HERE / 'replay.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.corpus()


def validate(record):
    assert record['status'] == 'passed'
    assert record['source_start'] == record['source_end']
    assert record['contract_freeze'] == 'fbd418e1'
    assert record['reference_count'] == 1136 and record['native_count'] == 4544
    cases = corpus()
    profiles = ('clang_O0', 'clang_O2', 'gcc_O2', 'sanitized')
    labels = {client+'-'+mode+'-'+arm for client in cases
              for mode in ('inline', 'shared') for arm in ('single', 'shared')}
    assert set(record['reference']) == labels
    assert set(record['native']) == {label+'-'+profile for label in labels for profile in profiles}
    commands = {r['label']: r for r in record['commands']}
    assert len(commands) == len(record['commands']) == 179
    assert all(r['exit_code'] == 0 for r in commands.values())
    assert commands['core-source']['stdout'] == ''
    for client, selected in cases.items():
        for mode in ('inline', 'shared'):
            for arm in ('single', 'shared'):
                label = client+'-'+mode+'-'+arm
                expected = [c['expected'] for c in selected]
                reference = [{k: row[k] for k in ('status', 'words', 'allocation_attempts')}
                             | dict(elements_held=0, fault=None) for row in expected]
                assert record['reference'][label] == reference
                assert [json.loads(line) for line in commands[label+'-reference']['stdout'].splitlines()] == reference
                assert commands[label+'-admit']['stdout'].startswith('checked ')
                assert label+'-emit' in commands and label+'-export' in commands
                for profile in profiles:
                    key = label+'-'+profile
                    assert record['native'][key] == expected
                    assert [json.loads(line) for line in commands[key]['stdout'].splitlines()] == expected
                    assert key+'-cc' in commands
                    if profile == 'sanitized': assert commands[key]['stderr'] == ''
    pairs = {(client, mode) for client in cases for mode in ('inline', 'shared')}
    assert len(record['comparisons']) == 6
    assert {(c['client'], c['calls']) for c in record['comparisons']} == pairs
    assert all(c['core_equal'] is True and c['c_equal'] is True for c in record['comparisons'])
    assert len(record['controls']) == 6
    assert {(c['client'], c['calls']) for c in record['controls']} == pairs
    for control in record['controls']:
        client, mode = control['client'], control['calls']
        case = next(c for c in cases[client] if c['id'] == control['case'])
        expected = case['expected']
        wrong = [0, 0, 0, 1] if client == 'application' else [0, 0]
        assert control['admitted'] is True and control['detected'] is True
        assert wrong != expected['words']
        assert control['native'] == expected | dict(words=wrong)
        assert control['reference'] == {k: expected[k] for k in ('status', 'allocation_attempts')} | dict(
            words=wrong, elements_held=0, fault=None)
        label = client+'-'+mode+'-mutant'
        assert commands[label+'-admit']['stdout'].startswith('checked ')
        assert json.loads(commands[label+'-reference']['stdout']) == control['reference']
        assert json.loads(commands[label+'-clang_O2']['stdout']) == control['native']
        for suffix in ('-export', '-clang_O2-cc'): assert label+suffix in commands


def expand(document):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'$ref'}: return visit(document['pool'][value['$ref']])
            return {k: visit(v) for k, v in value.items()}
        if isinstance(value, list): return list(map(visit, value))
        return value
    return visit(document['record'])


def retain(record, runs):
    validate(record)
    text = json.dumps(record).replace(str(runs.resolve()), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
    normalized = json.loads(text)
    pool, seen = {}, {}
    def compact(value):
        if isinstance(value, dict): value = {k: compact(v) for k, v in value.items()}
        elif isinstance(value, list): value = list(map(compact, value))
        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
        if isinstance(value, (dict, list, str)) and len(key) > 500:
            if key not in seen:
                name = 'value-'+str(len(pool))
                seen[key] = name
                pool[name] = value
            return {'$ref': seen[key]}
        return value
    result = dict(schema_version=1, record=compact(normalized), pool=pool,
        provenance='Actual source/tool pins, command receipts and observations. Local roots normalized and repeated data pooled reversibly; stdout byte lengths describe original streams. Generated Core/C and binaries remain uncommitted. Retention is not a new execution.')
    assert expand(result) == normalized
    validate(expand(result))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--runs', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.check:
        validate(expand(json.loads(args.check.read_text())))
        print('PASS: 1,136 Reference / 4,544 native observations, six matched pairs and six admitted controls')
    else:
        assert args.raw and args.runs and args.output
        result = retain(json.loads(args.raw.read_text()), args.runs)
        args.output.write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
