"""Check exact host grants and independent byte alias/call-count observations."""
from surface.tests.retained_evidence.core_source import admitted, declarations
import json
from pathlib import Path
import re

from .byte_normal_evidence import api_identity, base, native_reply

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/borrowed-bytes/admission'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'
FAMILY = '$VIVE_ROOT/surface/tests/libraries/borrowed-bytes/'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def validate(data):
    base(data, 'normal-source-byte-host-v1')
    corpus = json.loads((HERE / 'host/cases.json').read_text())
    contract = json.loads((HERE / 'normal-tools.json').read_text())
    commands = {c['label']: c for c in data['commands']}
    artifacts = {a['subject']: a for a in data['artifacts']}
    assert len(commands) == len(data['commands']) == 414
    assert len(artifacts) == len(data['artifacts']) == 6
    used, wanted, grants, observations = set(), set(), [], []

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        row = commands[label]
        used.add(label)
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    command('clang-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    for calls in corpus['call_strategies']:
        directory = '$RUNS/' + calls
        source, provider = directory + '/source.vive', directory + '/provider.vive'
        assert admitted(
            command(calls + '-provider-check', [CORE + 'vive', 'check', provider]))
        interface = json.loads(command(calls + '-provider-query', [CORE + 'declarations', provider]))
        for entry, rows in corpus['histories'].items():
            label = calls + '-' + entry
            wanted.add(label)
            artifact = artifacts[label]
            assert artifact['interface'] == interface
            for field, filename in [('source', 'source.vive'), ('provider', 'provider.vive'),
                    ('leaf', 'leaf.vive'), ('host', 'provider.c'), ('observer', 'observer.c'), ('aliases', 'aliases.c')]:
                captured = declarations(artifact[field]) if filename.endswith('.vive') else artifact[field]
                assert captured == (HERE / 'host' / filename).read_text()
            api = json.loads(command(label + '-api', ['$VIVE_ROOT/surface/vive', 'api', source,
                '--entry', entry, '--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']))
            assert api == artifact['api'] and api['profile'] == 'scalar-0-readonly-bytes'
            assert api['functions'][entry]['access'] == {'input': 'view'}
            api_identity(api)
            place = directory + '/' + entry
            program, mapping = place + '/program.vive', place + '/program.map.json'
            assert command(label + '-emit', ['$VIVE_ROOT/surface/vive', 'emit-core-export', source,
                '--entry', entry, '--calls', calls, '--output', program, '--map', mapping,
                '--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']) == ''
            assert admitted(
                command(label + '-check', [CORE + 'vive', 'check', program]))
            assert ':bytes' in artifact['core'] and ':mutbytes' not in artifact['core']
            assert artifact['map']['mappings']
            unsupported = command(label + '-reference-foreign', ['$LAKE', 'env', 'lean', '--run',
                FAMILY + 'av1/Reference.lean', program, 'surface_export', place + '/reference.json'], 1, '$VIVE_ROOT/core')
            assert 'reference execution does not support trusted foreign leaf' in unsupported
            for grant in corpus['grants']:
                argv = [CORE + 'nativeC', 'export', program, 'surface_export', 'vive_window']
                if grant['module'] is not None:
                    argv += ['--trust-foreign-module', directory + '/' + grant['module']]
                output = command(label + '-grant-' + grant['id'], argv, 0 if grant['accepted'] else 1)
                assert 'vive_window(' in output if grant['accepted'] else (
                    "foreign symbol 'vive_byte_probe' requires host trust for declaring module" in output)
                grants.append(dict(subject=label, grant=grant, accepted=grant['accepted']))
            for mode, flags in MODES.items():
                binary = place + '/' + mode
                command(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                    '-DOUTPUT_WORDS=' + ('1' if entry == 'ignore' else '2'), '-I', '$VIVE_ROOT/core/runtime',
                    place + '/generated.c', directory + '/provider.c', FAMILY + 'admission/host/observer.c', '-o', binary])
                for placement in corpus['guard_placements']:
                    for row in rows:
                        observed = json.loads(command(label + '-' + mode + '-' + placement + '-' + row['id'],
                            [binary, row['hex'], *map(str, row['inputs']), placement]))
                        native_reply(observed, dict(ok=row['ok'], words=row['words'], host_calls=row['host_calls']))
                        observations.append(dict(subject=label, mode=mode, placement=placement,
                            case=row['id'], receiver='native', observed=observed))
                if entry != 'whole':
                    empty, = [r for r in rows if r['id'] == 'empty']
                    observed = json.loads(command(label + '-' + mode + '-null-empty', [binary, '', '0', '0', 'null']))
                    native_reply(observed, dict(ok=empty['ok'], words=empty['words'], host_calls=empty['host_calls']))
                    observations.append(dict(subject=label, mode=mode, receiver='null-empty', observed=observed))
                if entry == 'whole':
                    alias_c = place + '/alias-export.c'
                    assert 'vive_alias(' in command(label + '-' + mode + '-alias-export', [CORE + 'nativeC',
                        'export', program, 'surface_export', 'vive_alias', '--trust-foreign-module', directory + '/leaf.vive'])
                    binary = place + '/aliases-' + mode
                    command(label + '-' + mode + '-alias-build', ['clang-18', '-std=c11', *flags,
                        '-I', '$VIVE_ROOT/core/runtime', alias_c, directory + '/provider.c',
                        FAMILY + 'admission/host/aliases.c', '-o', binary])
                    for index, row in enumerate(contract['host_aliases']):
                        observed = json.loads(command(label + '-' + mode + '-alias-' + row['id'], [binary, str(index)]))
                        native_reply(observed, dict(ok=row['ok'], words=row['words'], host_calls=int(row['ok'])))
                        observations.append(dict(subject=label, mode=mode, receiver='alias', case=row['id'], observed=observed))
    assert data['cases'] == grants and data['observations'] == observations
    assert wanted == set(artifacts) and used == set(commands)
    assert data['core_admissions'] == data['exact_exports'] == data['reference_refusals'] == 6
    assert data['refused_grants'] == 24 and data['native_observations'] == 252
    assert data['alias_observations'] == 60 and data['empty_null_observations'] == 12
