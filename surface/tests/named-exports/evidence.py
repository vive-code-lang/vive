"""Validate and retain exact named-export observations without build artifacts."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
APPLICATION = json.loads((HERE/'application-cases.json').read_text())
HELPERS = json.loads((HERE/'cases.json').read_text())
PROFILES = ('O0', 'O2', 'sanitized')


def observed(case):
    return dict(inputs=case['inputs'], ok=case['expected']['status']=='returned',
                words=case['expected']['words'], fault=None)


def validate(record):
    assert record['status'] == 'passed'
    assert record['oracle_freeze'] == '02b0ca13'
    assert record['source_state_start'] == record['source_state_end']
    assert record['reference_count'] == 976 and record['native_count'] == 2928
    labels = {kind+'-'+'-'.join(modes): cases for kind, cases in
              [('helpers', HELPERS['cases']), ('application', APPLICATION['cases'])]
              for modes in HELPERS['modes']}
    labels['helper-prefix'] = HELPERS['cases']
    assert set(record['reference']) == set(labels)
    assert set(record['native']) == {name+'-'+profile for name in labels for profile in PROFILES}
    commands = {command['label']: command for command in record['commands']}
    assert len(commands) == len(record['commands'])
    refusals = {r['id']: r['diagnostic'] for r in record['refusals']}
    assert set(refusals) == {'helpers-shared-shared-private-access', 'helpers-shared-inline-private-access',
                             'duplicate-inline', 'duplicate-shared'}
    for name, message in refusals.items():
        assert ("private to its module" if 'private-access' in name else
                "duplicate procedure 'surface_export'") in message
        assert commands[name]['stderr'] == message
    for name, command in commands.items():
        assert command['exit_code'] == (1 if name in refusals else 0)
        assert command['stderr_bytes'] == len(command['stderr'].encode())
    for label, cases in labels.items():
        wanted = [observed(c) for c in cases]
        assert record['reference'][label] == wanted
        assert [json.loads(line) for line in commands[label+'-reference']['stdout'].splitlines()] == wanted
        assert commands[label+'-admit']['stdout'].startswith('checked ')
        for profile in PROFILES:
            name = label+'-'+profile
            assert record['native'][name] == wanted
            assert [json.loads(line) for line in commands[name]['stdout'].splitlines()] == wanted
            assert name+'-cc' in commands and name+'-export' in commands
        assert commands[label+'-sanitized']['stderr'] == ''
    controls = {control['id']: control for control in record['controls']}
    assert len(controls) == len(record['controls']) == 4
    assert set(controls) == {'helpers-'+'-'.join(modes)+'-wrong-result' for modes in HELPERS['modes']}
    for name, control in controls.items():
        assert control['admitted'] is True and control['detected'] is True
        assert control['reference'] == control['native'] == dict(inputs=[1], ok=True, words=[2, 3], fault=None)
        assert commands[name+'-admit']['stdout'].startswith('checked ')
        assert json.loads(commands[name+'-reference']['stdout']) == control['reference']
        assert json.loads(commands[name+'-native']['stdout']) == control['native']


def validate_compatibility(record):
    assert record['status'] == 'passed' and record['source_start'] == record['source_end']
    assert record['baseline_revision'].startswith('02b0ca13')
    assert len(record['defaults']) == 8 and all(r['equal'] for r in record['defaults'])
    assert len(record['apis']) == 4 and all(r['equal'] for r in record['apis'])
    assert {r['mode'] for r in record['refusals']} == {'inline', 'shared'}
    assert all(r['outputs_unchanged'] for r in record['refusals'])
    for command in record['commands']:
        assert command['exit_code'] == (3 if command['label'].startswith('provider-collision-') else 0)


def expand(record):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'$ref'}: return visit(record['pool'][value['$ref']])
            return {key: visit(item) for key, item in value.items()}
        if isinstance(value, list): return list(map(visit, value))
        return value
    return visit(record['records'])


def retain(raw, reconciled_suffix=None, receiver_suffix=None):
    records = dict(qualified={})
    cohorts = [('qualified', '1')]
    if reconciled_suffix: cohorts.append(('reconciled', reconciled_suffix))
    if receiver_suffix: cohorts.append(('expanded_core', receiver_suffix))
    for cohort, suffix in cohorts:
        records[cohort] = {}
        for cc in ('clang', 'gcc'):
            name = 'run-'+cc+'-'+suffix; report = json.loads((raw/(name+'.json')).read_text())
            for command in report['commands']:
                label = command['label']
                command['stderr'] = (raw/name/(label+'.stderr')).read_text()
                if label.endswith('-export'):
                    command['stdout_artifact'] = 'Generated C remains outside retained evidence.'
                else: command['stdout'] = (raw/name/(label+'.stdout')).read_text()
            validate(report); records[cohort][cc] = report
    records['compatibility'] = json.loads((raw/'compatibility-1.json').read_text())
    validate_compatibility(records['compatibility'])

    def normalize(value):
        if isinstance(value, dict):
            result = {key: normalize(item) for key, item in value.items()}
            for stream in ('stdout', 'stderr'):
                if stream in result and stream+'_bytes' in result:
                    result['raw_'+stream+'_bytes'] = result[stream+'_bytes']
                    result[stream+'_bytes'] = len(result[stream].encode())
            return result
        if isinstance(value, list): return list(map(normalize, value))
        if isinstance(value, str):
            return value.replace(str(ROOT/'.local/spec-tools/lean-4.19.0-linux/bin/lake'), '$LAKE').replace(str(raw), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
        return value
    records = normalize(records)
    pool, seen = {}, {}

    def compress(value):
        if isinstance(value, dict): value = {key: compress(item) for key, item in value.items()}
        elif isinstance(value, list): value = list(map(compress, value))
        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
        if isinstance(value, (dict, list, str)) and len(key) > 500:
            if key not in seen:
                name = 'value-'+str(len(pool)); seen[key] = name; pool[name] = value
            return {'$ref': seen[key]}
        return value
    result = dict(schema_version=1, records=compress(records), pool=pool,
        provenance='Actual source/tool pins, command receipts and observations retained. Local prefixes normalized; repeated data reversibly pooled. Generated source and binaries remain build artifacts. No new execution or binary attestation is implied by retention.')
    assert expand(result) == records
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--reconciled-suffix')
    parser.add_argument('--receiver-suffix')
    args = parser.parse_args()
    if args.check:
        records = expand(json.loads(args.check.read_text()))
        assert set(records['qualified']) == {'clang', 'gcc'}
        for record in records['qualified'].values(): validate(record)
        for cohort in ('reconciled', 'expanded_core'):
            if cohort not in records: continue
            assert set(records[cohort]) == {'clang', 'gcc'}
            for cc, record in records[cohort].items():
                validate(record)
                for field in ('reference', 'native', 'controls'):
                    assert record[field] == records['qualified'][cc][field]
        validate_compatibility(records['compatibility'])
        print('PASS: frozen composition outcomes, admission, controls, native receipts and compatibility')
    else:
        assert args.raw and args.output
        args.output.write_text(json.dumps(retain(args.raw.resolve(), args.reconciled_suffix,
                                               args.receiver_suffix), indent=2)+'\n')


if __name__ == '__main__': main()
