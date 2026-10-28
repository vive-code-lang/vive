"""Retain and independently validate frozen collection-instance observations."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def validate(record):
    vector = json.loads((HERE.parent/'vector/cases.json').read_text())
    holdouts = json.loads((HERE/'holdouts.json').read_text())
    assert record['status'] == 'passed'
    assert record['freezes'] == dict(vector='61e26a79', holdouts='449e6c1f')
    assert record['source_state_start'] == record['source_state_end']
    assert record['reference_count'] == 104 and record['native_count'] == 312
    jobs = dict(vector=vector['cases'], identities=holdouts['identities'], deque=holdouts['deque'])
    jobs.update({'modules-'+entry: holdouts['identities'] for entry in holdouts['module_entries']})
    labels = {kind+'-'+strategy for kind in jobs for strategy in ('inline', 'shared')}
    assert set(record['reference']) == labels
    assert set(record['native']) == {label+'-'+profile for label in labels for profile in ('O0', 'O2', 'sanitized')}
    for kind, cases in jobs.items():
        for strategy in ('inline', 'shared'):
            label = kind+'-'+strategy
            for profile in ('reference', 'O0', 'O2', 'sanitized'):
                observed = record['reference'][label] if profile=='reference' else record['native'][label+'-'+profile]
                assert len(observed) == len(cases)
                for actual, case in zip(observed, cases):
                    expected = case['expected']
                    assert actual['status'] == ('trap' if expected['status']=='trapped' else expected['status'])
                    assert actual['words'] == expected.get('words', [])
                    if profile=='reference':
                        assert actual['fault'] is None and actual['elements_held'] == 0
                        if kind=='vector': assert actual['allocation_attempts'] == expected['allocation_attempts']
                    elif kind=='vector': assert actual == expected
                    else: assert actual['live_blocks'] == 0
    refusals = {c['id']: c['diagnostic']['code'] for c in record['refusals']}
    assert len(refusals) == len(record['refusals']) == 10
    assert refusals == {c['id']: c['diagnostic'] for c in holdouts['refusals']+holdouts['module_refusals']}
    controls = {c['id']: c for c in record['controls']}
    wanted = {kind+'-'+strategy+'-'+mutation: words
        for kind, mutation, words in [('vector', 'wrong-pop', [0,0,0,1]),
                                      ('vector', 'lost-refused-prefix', [2,0,0,0]),
                                      ('deque', 'wrong-end', [0,66])]
        for strategy in ('inline', 'shared')}
    assert set(controls) == set(wanted) and len(record['controls']) == 6
    for name, words in wanted.items():
        control = controls[name]
        assert control['admitted'] is True and control['detected'] is True
        assert control['reference']['words'] == control['native']['words'] == words
        assert control['reference']['status'] == control['native']['status'] == 'returned'
        assert control['reference']['elements_held'] == control['native']['live_blocks'] == 0
        assert control['reference']['fault'] is None
    commands = {c['label']: c for c in record['commands']}
    assert len(commands) == len(record['commands'])
    for name, command in commands.items():
        assert command['exit_code'] == (2 if name in refusals else 0)
        assert command['stderr_bytes'] == len(command['stderr'].encode())
    assert commands['core-source-identity']['exit_code'] == 0
    for label in labels:
        assert commands[label+'-admit']['stdout'].startswith('checked ')
        assert commands[label+'-sanitized']['stderr'] == ''
        for profile in ('O0', 'O2', 'sanitized'):
            for suffix in ('-export', '-cc', ''): assert label+'-'+profile+suffix in commands
            assert [json.loads(line) for line in commands[label+'-'+profile]['stdout'].splitlines()] == record['native'][label+'-'+profile]
        assert [json.loads(line) for line in commands[label+'-reference']['stdout'].splitlines()] == record['reference'][label]
    for label in controls:
        assert commands[label+'-admit']['stdout'].startswith('checked ')
        assert json.loads(commands[label+'-reference']['stdout']) == controls[label]['reference']
        assert json.loads(commands[label+'-native']['stdout']) == controls[label]['native']


def expand(record):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'$ref'}: return visit(record['pool'][value['$ref']])
            return {k: visit(v) for k, v in value.items()}
        if isinstance(value, list): return list(map(visit, value))
        return value
    return visit(record['records'])


def retain(raw, suffix, failed_suffix=None):
    records = dict(qualified={})
    for cc in ('clang', 'gcc'):
        name = 'replay-'+cc+'-'+suffix
        report = json.loads((raw/(name+'.json')).read_text())
        for command in report['commands']:
            label = command['label']
            command['stderr'] = (raw/name/(label+'.stderr')).read_text()
            if label.endswith('-export'):
                command['stdout_artifact'] = 'Generated C stays outside retained evidence.'
            else: command['stdout'] = (raw/name/(label+'.stdout')).read_text()
        validate(report); records['qualified'][cc] = report
    if failed_suffix:
        records['failed_source_checks'] = {}
        for cc in ('clang', 'gcc'):
            name = 'replay-'+cc+'-'+failed_suffix
            failed = json.loads((raw/(name+'.json')).read_text())
            assert failed['status'] == 'failed' and 'source_state_end' not in failed
            for field in ('reference', 'native', 'controls'):
                assert failed[field] == records['qualified'][cc][field]
            failed['traceback'] = (raw/(name+'.log')).read_text()
            failed['disposition'] = ('The final clean-source check rejected a concurrently refreshed '
                'docs/vive/results/site-integrity.json. The report was committed at 31c73092, '
                'then both complete runs repeated from a clean tree. This attempt is not qualification.')
            records['failed_source_checks'][cc] = failed
    def normalize(value):
        if isinstance(value, dict):
            result = {k: normalize(v) for k, v in value.items()}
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
        if isinstance(value, dict): value = {k: compress(v) for k, v in value.items()}
        elif isinstance(value, list): value = list(map(compress, value))
        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
        if isinstance(value, (dict, list, str)) and len(key)>500:
            if key not in seen:
                name = 'value-'+str(len(pool)); seen[key] = name; pool[name] = value
            return {'$ref': seen[key]}
        return value
    result = dict(schema_version=1, records=compress(records), pool=pool,
        provenance='Original pins, command receipts, diagnostics and observations retained; local prefixes normalized and raw stream byte lengths preserved. Repeated data pooled reversibly. Generated Core/C and binaries remain build artifacts. This is retention, not new execution or binary attestation.')
    assert expand(result) == records
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--suffix', default='1')
    parser.add_argument('--failed-suffix')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.check:
        records = expand(json.loads(args.check.read_text()))
        assert set(records['qualified']) == {'clang', 'gcc'}
        for record in records['qualified'].values(): validate(record)
        print('PASS: frozen values, allocation histories, refusals, controls and receipts')
    else:
        assert args.raw and args.output
        args.output.write_text(json.dumps(retain(args.raw.resolve(), args.suffix, args.failed_suffix), indent=2)+'\n')


if __name__ == '__main__': main()
