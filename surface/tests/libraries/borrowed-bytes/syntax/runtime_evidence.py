"""Join complete runtime receipts to independently frozen position histories."""
from importlib import import_module
import json
from pathlib import Path

from surface.tests.cross_layer.fault_diagnostics import FaultDiagnostic

HERE = Path(__file__).resolve().parent
faults = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
    '-fno-omit-frame-pointer']}


def validate(bundle):
    assert bundle['format'] == 'position-runtime-retained-v1'
    data = bundle['report']
    diagnostic = FaultDiagnostic.recorded(data)
    assert data['status'] == 'passed' and data['route'] == 'literal-position-runtime-v1'
    assert data['phase'] in ('baseline', 'candidate')
    commands = {r['label']: r for r in data['commands']}
    artifacts = {r['subject']: r for r in data['artifacts']}
    tapes = {r['subject']: r for r in bundle['reference_cases']}
    assert len(commands) == len(data['commands']) and len(artifacts) == len(data['artifacts'])
    assert len(tapes) == len(bundle['reference_cases'])
    for label, command in commands.items():
        expected = (1 if label.endswith('-missing-grant') else 2 if '-invalid-' in label
                    else 4 if label.startswith('observer-') and label.endswith(('-left-1', '-right-1')) else 0)
        assert command['exit_code'] == expected and 'outcome' not in command
    refs, native = {}, {}
    for row in data['observations']:
        if row['receiver'] == 'reference':
            key, table = row['subject'], refs
        else:
            assert row['receiver'] == 'native'
            key, table = (row['subject'], row['mode'], row['placement'], row['case']), native
        assert key not in table
        table[key] = row
    wanted_refs, wanted_native, wanted_artifacts = set(), set(), set()
    counts = dict(source_reference_observations=0, source_native_observations=0,
                  manual_reference_observations=0, manual_native_observations=0)

    def execute(subject, rows, kind, provider, provider_text, outputs):
        wanted_refs.add(subject)
        ref = refs[subject]
        assert ref['kind'] == kind
        observed = ref['observed']
        sites = observed['fault_sites']
        faults.validate_fault_sites(dict(provider=provider_text), sites, provider)
        expected = []
        tape = []
        for row in rows:
            answer = faults.reference_answer(dict(fault=row.get('fault'), **{
                k: row[k] for k in ('inputs', 'ok', 'words')}), provider, sites, diagnostic)
            expected.append(dict(id=row['id'], ok=row['ok'], words=row['words'], fault=answer['fault'],
                                 unchanged_memory=True, allocations=0))
            tape.append(dict(id=row['id'], bytes=list(bytes.fromhex(row['hex'])), inputs=row['inputs'],
                             ok=row['ok'], words=row['words'], fault=row.get('fault')))
        assert observed == dict(cases=len(rows), fault_sites=sites, observations=expected)
        command = commands[subject + '-reference']
        assert command['argv'][-1] == tapes[subject]['path']
        assert tapes[subject]['cases'] == tape and json.loads(command['stdout']) == observed
        counts[kind + '_reference_observations'] += len(rows)
        assert commands[subject + '-export']['stdout'].strip()
        for mode, flags in MODES.items():
            build = commands[subject + '-' + mode + '-build']
            assert build['argv'][:2] == ['clang-18', '-std=c11']
            assert build['argv'][2:2 + len(flags)] == flags
            assert '-DOUTPUT_WORDS=' + str(outputs) in build['argv']
            for placement in ('left', 'right'):
                for row in rows:
                    key = subject, mode, placement, row['id']
                    wanted_native.add(key)
                    actual = native[key]
                    assert actual['kind'] == kind
                    assert actual['observed'] == dict(ok=row['ok'], words=row['words'], trace=row.get('trace', []))
                    receipt = commands[subject + '-' + mode + '-' + placement + '-' + row['id']]
                    assert receipt['argv'][1:] == [row['hex'], *map(str, row['inputs']), placement]
                    assert json.loads(receipt['stdout']) == actual['observed']
                    counts[kind + '_native_observations'] += 1

    for name in ('literal-positions.json', 'literal-ordering.json', 'position-faults.json'):
        corpus = json.loads((HERE / name).read_text())
        group = name.removesuffix('.json')
        ordering = name == 'literal-ordering.json'
        cases = [dict(id='fault-holdout', **corpus)] if name == 'position-faults.json' else corpus['cases']
        provider = ('$VIVE_ROOT/' + corpus['provider'] if name == 'literal-positions.json'
                    else '$RUNS/' + group + '/' + ('model.vive' if ordering else 'provider.vive'))
        provider_text = ((HERE.parents[4] / corpus['provider']).read_text() if name == 'literal-positions.json'
                         else corpus['reference_provider'] if ordering else corpus['provider'])
        for case in cases:
            if case[data['phase']]['status'] != 'checked':
                continue
            for entry in dict.fromkeys(r.get('entry', 'run') for r in case['observations']):
                rows = [r for r in case['observations'] if r.get('entry', 'run') == entry]
                for strategy in ('inline', 'shared'):
                    subject = group + '-' + case['id'] + '-' + entry + '-' + strategy
                    for label in [subject, *([subject + '-model'] if ordering else [])]:
                        wanted_artifacts.add(label)
                        artifact = artifacts[label]
                        assert artifact['kind'] == 'source' and artifact['source'] == case['source']
                        assert artifact['api']['profile'] == 'scalar-0-readonly-bytes'
                        assert artifact['mapping']['mappings'] and artifact['core'].strip()
                        assert commands[label + '-emit']['exit_code'] == 0
                        assert commands[label + '-Core-check']['stdout'].startswith('checked ')
                    if ordering:
                        assert commands[subject + '-missing-grant']['exit_code'] == 1
                        assert commands[subject + '-export']['argv'][-2:] == [
                            '--trust-foreign-module', '$RUNS/' + group + '/provider.vive']
                    execute(subject, rows, 'source', provider, provider_text, 1 if entry == 'ignore' else 2)
    control = json.loads((HERE / 'position-controls.json').read_text())
    wanted_artifacts.add('manual')
    assert artifacts['manual'] == dict(subject='manual', kind='manual', core=(HERE / control['source']).read_text())
    assert commands['manual-Core-check']['stdout'] == 'checked 8 procedures\n'
    for entry in dict.fromkeys(r['entry'] for r in control['cases']):
        rows = [dict(inputs=control['inputs'], **r) for r in control['cases'] if r['entry'] == entry]
        execute('manual-' + entry, rows, 'manual', '$RUNS/manual/program.vive', artifacts['manual']['core'], 1)
    assert set(refs) == set(tapes) == wanted_refs and set(native) == wanted_native
    assert set(artifacts) == wanted_artifacts
    for name, count in counts.items():
        assert data[name] == count
    assert data['core_admissions'] == len(artifacts)
    assert data['observer_checks'] == 24
    for outputs in (1, 2):
        assert commands['observer-' + str(outputs) + '-build']['exit_code'] == 0
        for placement in ('left', 'right'):
            prefix = 'observer-' + str(outputs) + '-' + placement
            for mode in range(4):
                assert commands[prefix + '-' + str(mode)]['exit_code'] == (4 if mode == 1 else 0)
            for index in range(2):
                assert commands[prefix + '-invalid-' + str(index)]['exit_code'] == 2
