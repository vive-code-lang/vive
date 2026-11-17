"""Validate the private byte candidate without asserting normal tool admission."""
from surface.tests.retained_evidence.core_source import admitted, declarations
import json
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/borrowed-bytes/admission'
FAMILY = '$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def validate(data):
    corpus = json.loads((HERE / 'candidate.json').read_text())
    correction = json.loads((HERE / 'candidate-corrections.json').read_text())
    runtime = json.loads((HERE / 'candidate-runtime.json').read_text())
    identity = json.loads((HERE / 'resource-identity.json').read_text())
    assert data['status'] == 'passed' and data['route'] == 'private-source-byte-profile-v1'
    assert data['normal_byte_admission'] is data['source_dirty'] is False
    # This reader qualifies one retained run, not whichever provider is current.
    assert data['source_revision'] == 'dff3f2cf144d440ff5d52e54efac1141777b320f'
    assert data['core_tools_built_from'] == 'dc3324d2e0e733162716b658426a4657037643fd'
    assert data['freezes'] == {'candidate.json': 'a735e6604ecc5410a05663705625d20c88a84948',
        **dict.fromkeys(['candidate-corrections.json', 'resource-identity.json', 'resource-identity.vive',
                        'resource-identity-provider.vive'], 'fb0f83b30f7b4958b6d93f0921a8951351ab48af'),
        'candidate-runtime.json': '20d8c7846e983d3256923170f4477fd5f2c230eb'}
    commands = {c['label']: c for c in data['commands']}
    assert len(commands) == len(data['commands']) == 1550
    used = set()

    def api_identity(api):
        contract = {k: v for k, v in api.items() if k != 'fingerprint'}
        assert hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest() == api['fingerprint']

    def command(label, argv, *, cwd='$VIVE_ROOT'):
        row = commands[label]
        used.add(label)
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == 0 and not row['stderr'] and 'outcome' not in row
        return row['stdout']

    command('clang-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    paths = {**{n: '$VIVE_ROOT/' + p for n, p in corpus['providers'].items()},
        'resource-identity': FAMILY + 'admission/' + identity['provider'],
        'av1': '$VIVE_ROOT/ports/ffmpeg/av1_obu/header.vive'}
    providers = {p['name']: p for p in data['providers']}
    assert len(providers) == len(data['providers']) == 3 and set(providers) == set(paths)
    for name, path in paths.items():
        assert admitted(
            command(name + '-provider-check', [CORE + 'vive', 'check', path]))
        assert json.loads(command(name + '-query', [CORE + 'declarations', path])) == providers[name]['interface']
        relative = path.removeprefix('$VIVE_ROOT/')
        historical = subprocess.check_output(
            ['git', 'show', data['source_revision'] + ':' + relative], cwd=ROOT, text=True)
        assert declarations(providers[name]['source']) == declarations(historical)
    artifacts = {a['subject']: a for a in data['artifacts']}
    assert len(artifacts) == len(data['artifacts']) == 48
    wanted, observations = set(), []
    for row in corpus['accepted']:
        for strategy in ('inline', 'shared'):
            for storage in ('ordinary', 'temporary', 'lazy'):
                label = row['id'] + '-' + strategy + '-' + storage
                wanted.add(label)
                artifact = artifacts[label]
                assert artifact['files'] == (correction['files'] if row['id'] == correction['case'] else row['files'])
                assert artifact['api']['profile'] == row['profile']
                api_identity(artifact['api'])
                assert set(artifact['api']['functions']) == {row['entry']}
                if row['profile'] == 'scalar-0-readonly-bytes':
                    public = artifact['api']['functions'][row['entry']]
                    assert public['parameters'][0] == ['input', 'Bytes']
                    assert public['access'] == {'input': 'view'}
                assert (':bytes' in artifact['core']) == (row['profile'] == 'scalar-0-readonly-bytes')
                assert ':mutbytes' not in artifact['core']
                assert artifact['mapping'] and all(1 <= m['core_line'] <= len(artifact['core'].splitlines())
                                                  for m in artifact['mapping'])
                directory = '$RUNS/' + row['id'] + '/' + strategy + '-' + storage
                program = directory + '/program.vive'
                assert admitted(
                    command(label + '-check', [CORE + 'vive', 'check', program]))
                if not row['runtime']:
                    continue
                rows = corpus['unused_root_cases'] if row['runtime'] == 'unused-root' else runtime['cases'][row['runtime']]
                observed = json.loads(command(label + '-reference',
                    ['$LAKE', 'env', 'lean', '--run', FAMILY + 'av1/Reference.lean', program,
                     'surface_export', directory + '/cases.json'], cwd='$VIVE_ROOT/core'))
                assert observed == dict(cases=len(rows), accepted=sum(r['ok'] for r in rows),
                    refused=sum(not r['ok'] for r in rows), unchanged_memory=len(rows), allocations=0)
                observations.append(dict(subject=label, receiver='reference', observed=observed))
                assert 'vive_window(' in command(label + '-export',
                    [CORE + 'nativeC', 'export', program, 'surface_export', 'vive_window'])
                for mode, flags in MODES.items():
                    binary = directory + '/' + mode
                    command(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                        '-DOUTPUT_WORDS=' + ('1' if row['runtime'] == 'unused-root' else '2'),
                        '-I', '$VIVE_ROOT/core/runtime', directory + '/generated.c',
                        FAMILY + 'window-outcomes/observer.c', '-o', binary])
                    for placement in ('left', 'right'):
                        for case in rows:
                            observed = json.loads(command(label + '-' + mode + '-' + placement + '-' + case['id'],
                                [binary, case['hex'], *map(str, case['inputs']), placement]))
                            assert type(observed['ok']) is bool and all(type(w) is int for w in observed['words'])
                            assert observed == dict(ok=case['ok'], words=case['words'])
                            observations.append(dict(subject=label, receiver='native', mode=mode,
                                placement=placement, case=case['id'], observed=observed))
    assert wanted == set(artifacts)
    assert data['observations'] == observations
    refused = {r['id']: r for r in data['refusals']}
    assert len(refused) == len(data['refusals']) == len(corpus['rejected']) == 15
    for row in corpus['rejected']:
        assert refused[row['id']]['source'] == row['source']
        assert refused[row['id']]['diagnostic']['code'] == row['diagnostic']
    legacy = {r['subject']: r for r in data['legacy']}
    assert len(legacy) == len(data['legacy']) == 48
    wanted = set()
    for provider, source, entries in [('av1', 'av1/program.vive', ['header', 'via', 'window', 'ignore', 'repeated']),
            ('window-outcome-provider', 'window-outcomes/source.vive', ['run', 'ignore']),
            ('resource-identity', 'admission/resource-identity.vive', ['run'])]:
        for entry in entries:
            for strategy in ('inline', 'shared'):
                for storage in ('ordinary', 'temporary', 'lazy'):
                    label = provider + '-' + entry + '-' + strategy + '-' + storage
                    wanted.add(label)
                    row = legacy[label]
                    assert row['source'] == (HERE.parent / source).read_text()
                    selected, control = row['candidate_api'], row['control_api']
                    api_identity(selected)
                    api_identity(control)
                    if provider == 'resource-identity':
                        # The frozen fingerprint describes the whole API,
                        # including unused Done. These receipts select run and
                        # deliberately close its domains down to N alone.
                        whole = dict(profile='scalar-0', module='resource_byte_identity',
                            domains={'Done': [0, 0], 'N': [0, 9]},
                            functions={'run': {'parameters': [], 'result': 'N'}})
                        assert hashlib.sha256(json.dumps(whole, sort_keys=True, separators=(',', ':')).encode()).hexdigest() == identity['expected_fingerprint']
                        projection = {**whole, 'domains': {'N': [0, 9]}}
                        assert selected == control
                        assert {k: v for k, v in selected.items() if k != 'fingerprint'} == projection
                        assert selected['profile'] == identity['expected_profile']
                        assert ':bytes' not in row['core']
                    else:
                        assert selected['profile'] == 'scalar-0-readonly-bytes'
                        assert control['profile'] == 'scalar-0-internal-byte-views'
                        assert {k: v for k, v in selected.items() if k not in ('profile', 'fingerprint')} == {
                            k: v for k, v in control.items() if k not in ('profile', 'fingerprint')}
                    program = '$RUNS/legacy-' + provider + '/' + entry + '-' + strategy + '-' + storage + '.vive'
                    assert admitted(
                        command('legacy-' + label + '-check', [CORE + 'vive', 'check', program]))
    assert wanted == set(legacy) and used == set(commands)
    assert data['core_admissions'] == 99
    assert data['reference_observations'] == runtime['expected_reference_observations'] == 216
    assert data['native_observations'] == runtime['expected_native_observations'] == 1296
