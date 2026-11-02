"""Actual Fault receipts checked against frozen source intent and Core anchors."""
from importlib import import_module
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
BASE = '$VIVE_ROOT/surface/tests/libraries/multi-output'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'
controls = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def validate(data):
    diagnostic = controls.recorded_diagnostic(data)
    assert data['status'] == 'passed' and data['route'] == 'internal-word-fault-publication-v1'
    assert data['source_dirty'] is False and data['normal_admission'] is False
    assert data['oracle_freeze'] == '3ee094f8'
    assert data['native_projection'] == ['inputs', 'ok', 'words']
    assert data['reference_route'] == 'source-anchored-specialized-fault-symbols'
    assert data['reference_chunk_subjects'] == 8
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    corpus = json.loads((HERE / 'faults.json').read_text())['families']
    families = {f['id']: f for f in corpus}
    commands = {r['label']: r for r in data['commands']}
    assert len(commands) == len(data['commands']) == 2094
    providers = {r['family']: r for r in data['providers']}
    assert len(providers) == len(data['providers']) == 16 and set(providers) == set(families)
    subjects = {r['subject']: r for r in data['subjects']}
    assert len(subjects) == len(data['subjects']) == 224
    runs = {(r['subject'], r['receiver'], r.get('mode', 'reference')): r for r in data['runs']}
    assert len(runs) == len(data['runs']) == 896
    used, wanted, observed = set(), set(), set()

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row

    command('compiler-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    for family in corpus:
        name = family['id']
        directory = '$RUNS/' + name
        provider, source = directory + '/provider.vive', directory + '/source.vive'
        record = providers[name]
        assert record['program'] == family['provider'] and record['source'] == family['source']
        command(name + '-provider-check', [CORE + 'vive', 'check', provider])
        query = command(name + '-declarations', [CORE + 'declarations', provider])
        assert json.loads(query['stdout']) == record['interface']
        assert any(p['name'] == 'deliver' for p in record['interface']['procedures'])
        normal = {r['action']: r for r in record['normal']}
        assert len(normal) == len(record['normal']) == 3 and set(normal) == {'check', 'inline', 'shared'}
        for action, row in normal.items():
            product = directory + '/normal-' + action + '.vive'
            mapping = product.removesuffix('.vive') + '.map.json'
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
            argv = (['$VIVE_ROOT/surface/vive', 'check', source, *common] if action == 'check' else
                ['$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                 '--output', product, '--map', mapping, *common])
            result = command(name + '-normal-' + action, argv, 2)
            assert row['reply'] == json.loads(result['stderr'])
            assert row['reply']['status'] == 'rejected' and row['reply']['diagnostic']['code'] == 'S_LIBRARY'
            assert row['absent_outputs'] == [product, mapping]
        forms = [(s, c) for s in ('ordinary', 'temporary', 'lazy') for c in ('inline', 'shared')] + [('manual', 'core')]
        for storage, calls in forms:
            for entry in ('run', 'ignore'):
                subject = '-'.join((name, storage, calls, entry))
                wanted.add(subject)
                row = subjects[subject]
                assert {k: row[k] for k in ('family', 'storage', 'calls', 'entry')} == dict(
                    family=name, storage=storage, calls=calls, entry=entry)
                place = directory + '/' + '-'.join((storage, calls, entry))
                program = place + '/program.vive'
                width = 1 if entry == 'ignore' else family['width']
                procedure = 'observe' if storage == 'manual' else 'surface_export'
                assert row['path'] == program and row['procedure'] == procedure
                assert (row['inputs'], row['outputs']) == (family['inputs'], width)
                assert row['cases'] == [c for c in family['cases'] if c['entry'] == entry]
                assert row['observer'] == controls.native_observer(family['inputs'], width)
                assert isinstance(row['program'], str) and row['program']
                if storage == 'manual':
                    assert row['program'] == controls.manual(family, entry) and row['reply'] is None
                else:
                    emission = command(subject + '-emit', ['$VIVE_ROOT/.venv/bin/python', BASE + '/emit.py',
                        source, '--provider', provider, '--interface', directory + '/interface.json', '--entry', entry,
                        '--calls', calls, '--storage', storage, '--output', program])
                    reply = json.loads(emission['stdout'])
                    assert row['reply'] == reply and reply['public_admission'] is False
                    assert reply['status'] == 'experimental-structured-word-emission'
                    assert reply['source'] == family['source'] and reply['storage'] == storage
                    assert reply['inputs'] == family['inputs'] and reply['outputs'] == width and reply['mappings']
                    domains = {'N': [0, 9]} if entry == 'ignore' or not family['kind'].startswith('empty') else {}
                    if family['inputs']:
                        domains['Mode'] = [0, 9]
                    contract = dict(profile='scalar-0', module='word_fault_candidate', domains=domains,
                        functions={entry: {'parameters': [['mode', 'Mode']] if family['inputs'] else [],
                                           'result': 'N' if entry == 'ignore' else 'Answer'}})
                    if entry == 'run':
                        contract['sums'] = {'Answer': [[tag, [] if family['kind'].startswith('empty') else
                            ['N'] if tag == 'Err' else ['Bool', 'N', 'N']] for tag in family['order']]}
                    fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                    assert reply['api'] == {**contract, 'fingerprint': fingerprint}
                    for mapping_row in reply['mappings']:
                        assert 1 <= mapping_row['core_line'] <= len(row['program'].splitlines())
                        assert 1 <= mapping_row['line'] <= len(family['source'].splitlines())
                        assert 1 <= mapping_row['column'] <= len(family['source'].splitlines()[mapping_row['line'] - 1])
                header = next(line for line in row['program'].splitlines() if line.startswith('proc ' + procedure + ' '))
                formals = header.split(' ok ', 1)[0]
                assert len(re.findall(r'\b\w+:word\b', formals)) == family['inputs']
                assert len(re.findall(r'\b\w+\?:word\b', formals)) == width
                command(subject + '-check', [CORE + 'vive', 'check', program])
                exported = command(subject + '-export', [CORE + 'nativeC', 'export', program, procedure, 'vive_arguments'])
                assert type(exported['stdout_bytes']) is int and exported['stdout_bytes'] > 0
                for mode, flags in MODES.items():
                    binary = place + '/' + mode
                    command(subject + '-' + mode + '-build', ['clang-18', '-std=c11', *flags, '-I', '$VIVE_ROOT/core/runtime',
                        place + '/generated.c', place + '/observer.c', '-o', binary])
                    actual = command(subject + '-' + mode, [binary, '--batch'])
                    assert actual['stdin'] == ''.join(' '.join(map(str, c['inputs'])) + '\n' for c in row['cases'])
                    values = [json.loads(line) for line in actual['stdout'].splitlines()]
                    answers = [{k: c[k] for k in ('inputs', 'ok', 'words')} for c in row['cases']]
                    assert values == answers and all(set(v) == {'inputs', 'ok', 'words'} for v in values)
                    key = subject, 'native', mode
                    assert runs[key]['observed'] == answers and 'fault_sites' not in runs[key]
                    observed.add(key)
    assert wanted == set(subjects)
    for offset in range(0, len(data['subjects']), 8):
        index = offset // 8
        row = command('reference-' + str(index), ['$LAKE', 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/cross_layer/WordFaultReference.lean', '$RUNS/reference-' + str(index) + '.json'],
            cwd='$VIVE_ROOT/core')
        replies = [json.loads(line) for line in row['stdout'].splitlines()]
        chunk = data['subjects'][offset:offset + 8]
        assert [r['subject'] for r in replies] == [s['subject'] for s in chunk]
        for subject, reply in zip(chunk, replies):
            family = families[subject['family']]
            provider = '$RUNS/' + family['id'] + '/provider.vive'
            controls.validate_fault_sites(family, reply['fault_sites'], provider)
            answers = [controls.reference_answer(c, provider, reply['fault_sites'], diagnostic) for c in subject['cases']]
            assert reply['observed'] == answers
            key = subject['subject'], 'reference', 'reference'
            assert runs[key]['observed'] == answers and runs[key]['fault_sites'] == reply['fault_sites']
            observed.add(key)
    assert observed == set(runs) and used == set(commands)
    assert data['core_admissions'] == 240 and data['normal_refusals'] == 48
    assert data['reference_observations'] == sum(len(r['observed']) for r in data['runs'] if r['receiver'] == 'reference') == 840
    assert data['native_observations'] == sum(len(r['observed']) for r in data['runs'] if r['receiver'] == 'native') == 2520
