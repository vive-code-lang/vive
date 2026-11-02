"""Validate complete window/refusal receipts against the frozen literal corpus."""
from surface.tests.retained_evidence.core_source import admitted, declarations
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
FAMILY = ROOT / 'surface/tests/libraries/borrowed-bytes/window-outcomes'
PREFIX = '$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/window-outcomes/'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'
REFERENCE = '$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/av1/Reference.lean'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def validate(data):
    corpus = json.loads((FAMILY / 'cases.json').read_text())
    guards = json.loads((FAMILY / 'guards.json').read_text())
    assert data['status'] == 'passed' and data['route'] == 'internal-byte-window-outcomes-v1'
    assert data['source_dirty'] is data['normal_byte_admission'] is data['core_implementation_changes'] is False
    assert data['cases'] == corpus and data['guards'] == guards
    assert data['source'] == (FAMILY / 'source.vive').read_text()
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    assert data['freezes'] == {**dict.fromkeys(['source.vive', 'provider.vive', 'control.vive', 'cases.json'],
        '58f089758b222654cbc08ef5281e9b7cecaa7607'), **dict.fromkeys(['guards.json', 'invalid-payload.vive'],
        'f6b485bd23c8648700bfa91f7557acb8947aac41')}
    commands = {c['label']: c for c in data['commands']}
    artifacts = {a['subject']: a for a in data['artifacts']}
    assert len(commands) == len(data['commands']) == 1642
    assert len(artifacts) == len(data['artifacts']) == 27
    used, observations = set(), []

    def command(label, argv, *, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    command('clang-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    providers = {p['name']: p for p in data['providers']}
    assert len(providers) == len(data['providers']) == 2
    for name in ('provider.vive', guards['provider']):
        provider = providers[name]
        assert declarations(provider['source']) == (FAMILY / name).read_text()
        assert admitted(
            command(name + '-check', [CORE + 'vive', 'check', PREFIX + name]))
        interface = json.loads(command(name + '-query', [CORE + 'declarations', PREFIX + name]))
        assert provider['interface'] == interface
        proc, = interface['procedures']
        assert proc['name'] == 'probe'
        assert not any(proc[k] for k in ('params', 'keyParams', 'orderParams'))
        assert [(f['name'], f['ty'], f['entry'], f['ok'], f['err']) for f in proc['formals']] == [
            ('input', {'kind': 'bytes'}, True, True, True),
            ('first', {'kind': 'word'}, True, False, False),
            ('last', {'kind': 'word'}, True, False, False),
            ('value', {'kind': 'word'}, False, True, True)]

    subjects = []
    for guard in (False, True):
        for strategy in corpus['strategies']:
            for storage in corpus['storage']:
                for entry in corpus['source_entries']:
                    label = ('guard-' if guard else '') + strategy + '-' + storage + '-' + entry
                    artifact = artifacts[label]
                    assert (artifact['entry'], artifact['strategy'], artifact['storage'], artifact['provider']) == (
                        entry, strategy, storage, guards['provider'] if guard else 'provider.vive')
                    assert artifact['api']['profile'] == 'scalar-0-internal-byte-views'
                    assert set(artifact['api']['functions']) == {'run', 'ignore'}
                    assert artifact['core'].count('private proc surface_byte_outcome_') == 1
                    assert all(1 <= m['core_line'] <= len(artifact['core'].splitlines()) for m in artifact['mapping'])
                    rows = []
                    for row in corpus['cases']:
                        outcome = next(c for c in guards['cases'] if c['id'] == row['id']) if guard else row
                        words = outcome['words'] if entry == 'run' or not outcome['ok'] else [1]
                        rows.append({**row, 'ok': outcome['ok'], 'words': words})
                    subjects.append((label, 'surface_export', rows, 4 if entry == 'run' else 1, ()))
    for mutation in (None, *corpus['mutations']):
        label = 'manual' if mutation is None else mutation['id']
        text = (FAMILY / 'control.vive').read_text()
        if mutation is not None:
            text = text.replace(mutation['replace'], mutation['with_text'])
        assert declarations(artifacts[label]['core']) == text and artifacts[label]['mutation'] == mutation
        subjects.append((label, corpus['manual_entry'], corpus['cases'], 4,
                         () if mutation is None else mutation['detections']))
    assert {s[0] for s in subjects} == set(artifacts)
    for label, entry, rows, outputs, detections in subjects:
        directory = '$RUNS/' + label
        program = directory + '/program.vive'
        assert admitted(
            command(label + '-check', [CORE + 'vive', 'check', program]))
        if detections:
            for row in rows:
                detected = row['id'] in detections
                reply = command(label + '-reference-' + row['id'],
                    ['$LAKE', 'env', 'lean', '--run', REFERENCE, program, entry, directory + '/' + row['id'] + '.json'],
                    code=int(detected), cwd='$VIVE_ROOT/core')
                if detected:
                    assert 'expected' in reply and 'case 0:' in reply
                else:
                    assert json.loads(reply) == dict(cases=1, accepted=int(row['ok']), refused=int(not row['ok']),
                                                    unchanged_memory=1, allocations=0)
                observations.append(dict(subject=label, receiver='reference', case=row['id'], detected=detected))
        else:
            observed = json.loads(command(label + '-reference',
                ['$LAKE', 'env', 'lean', '--run', REFERENCE, program, entry, directory + '/cases.json'], cwd='$VIVE_ROOT/core'))
            assert observed == dict(cases=len(rows), accepted=sum(r['ok'] for r in rows),
                refused=sum(not r['ok'] for r in rows), unchanged_memory=len(rows), allocations=0)
            observations.append(dict(subject=label, receiver='reference', observed=observed))
        exported = command(label + '-export', [CORE + 'nativeC', 'export', program, entry, 'vive_window'])
        assert 'vive_window(' in exported
        for mode, flags in MODES.items():
            binary = directory + '/' + mode
            command(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                '-DOUTPUT_WORDS=' + str(outputs), '-I', '$VIVE_ROOT/core/runtime',
                directory + '/generated.c', PREFIX + 'observer.c', '-o', binary])
            for placement in ('left', 'right'):
                for row in rows:
                    observed = json.loads(command(label + '-' + mode + '-' + placement + '-' + row['id'],
                        [binary, row['hex'], *map(str, row['inputs']), placement]))
                    assert type(observed['ok']) is bool and all(type(w) is int and 0 <= w < 2**64 for w in observed['words'])
                    assert (observed != dict(ok=row['ok'], words=row['words'])) == (row['id'] in detections)
                    observations.append(dict(subject=label, receiver='native', mode=mode, placement=placement,
                        case=row['id'], observed=observed, detected=row['id'] in detections))
    assert used == set(commands)
    assert data['observations'] == observations
    assert (data['reference_observations'], data['native_observations']) == (225, 1350)
    assert (data['wrong_reference_observations'], data['wrong_native_observations']) == (18, 108)
