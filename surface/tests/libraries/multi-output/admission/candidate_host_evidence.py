"""Check exact module grants and native observations without foreign Reference parity."""
from importlib import import_module
import json
import re

sources = import_module('surface.tests.libraries.multi-output.admission.candidate_sources')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    assert data['status'] == 'passed' and data['route'] == 'normal-word-host-authority-v1'
    assert data['source_dirty'] is False and data['normal_loader_candidate'] is True and data['qualified_release'] is False
    assert data['base_contract_freeze'] == 'fb5e040c' and data['source_profile_freeze'] == '704f8194'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    corpus = sources.read()
    commands = {r['label']: r for r in data['commands']}
    assert len(commands) == len(data['commands']) == 148
    artifacts = {(r['order'], r['calls']): r for r in data['artifacts']}
    assert len(artifacts) == len(data['artifacts']) == 4
    cases = {(r['order'], r['calls'], r['id']): r for r in data['cases']}
    assert len(cases) == len(data['cases']) == 20
    used, wanted = set(), set()

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row

    command('compiler-version', ['clang-18', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    native = 0
    for order, source_text in corpus['sources'].items():
        directory = '$RUNS/' + order + '/foreign'
        source, provider = directory + '/source.vive', directory + '/foreign.vive'
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        checked = json.loads(command(order + '-check', ['$VIVE_ROOT/surface/vive', 'check', source, *common])['stdout'])
        assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
        api = json.loads(command(order + '-api', ['$VIVE_ROOT/surface/vive', 'api', source, '--entry', 'run', *common])['stdout'])
        inspected = json.loads(command(order + '-inspect', ['$VIVE_ROOT/surface/vive', 'edit', 'inspect', source, '--entry', 'run', *common])['stdout'])
        assert inspected['validation'] == 'surface-check-passed' and inspected['core_admission'] == 'not-run'
        history = next(h for h in corpus['histories'] if h['order'] == order)
        intended = [dict(c, host_calls=1 if c['inputs'][0] <= 9 else 0) for c in history['baseline']] + history['host_extra']
        for calls in ('inline', 'shared'):
            wanted.add((order, calls))
            artifact = artifacts[order, calls]
            name = order + '-' + calls
            place = directory + '/' + calls
            program, mapping = place + '/program.vive', place + '/program.map.json'
            assert artifact['source'] == source_text and artifact['provider'] == corpus['files']['foreign.vive']
            assert artifact['api'] == api and artifact['inspection'] == inspected
            assert artifact['host'] == corpus['host_source'] and artifact['cases'] == intended
            assert artifact['mappings']['mappings'] and 'call deliver ' in artifact['core']
            assert 'return 4;' in artifact['observer'] and 'extern unsigned vive_word_calls;' in artifact['observer']
            assert 'fault' not in artifact['observer']
            emitted = command(name + '-emit', ['$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run',
                '--calls', calls, '--output', program, '--map', mapping, *common])
            assert emitted['stdout'] == ''
            command(name + '-Core-check', [CORE + 'vive', 'check', program])
            reference = command(name + '-reference-foreign', ['$LAKE', 'env', 'lean', '--run',
                '$VIVE_ROOT/surface/tests/results/Reference.lean', program, 'surface_export', '1'], 1, '$VIVE_ROOT/core')
            assert 'reference execution does not support trusted foreign leaf' in reference['stderr']
            base = [CORE + 'nativeC', 'export', program, 'surface_export', 'vive_arguments']
            for case in (c for c in corpus['cases'] if c['kind'] == 'native-export'):
                argv = base.copy()
                grant = case['grant']
                if grant != 'none':
                    target = source if grant == 'source.vive' else program if grant == 'emitted.vive' else directory + '/' + grant
                    argv += ['--trust-foreign-module', target]
                actual = command(name + '-' + case['id'], argv, case['exit_code'])
                assert cases[order, calls, case['id']] == dict(order=order, calls=calls, id=case['id'],
                    grant=grant, expected=case['expected'], status='passed')
                if case['exit_code']:
                    assert case['expected'] in actual['stderr']
                else:
                    assert type(actual['stdout_bytes']) is int and actual['stdout_bytes'] > 0
            modes = {r['mode']: r['observed'] for r in artifact['native']}
            assert len(modes) == len(artifact['native']) == 3 and set(modes) == set(MODES)
            for mode, flags in MODES.items():
                binary = place + '/' + mode
                command(name + '-' + mode + '-build', ['clang-18', '-std=c11', *flags, '-I', '$VIVE_ROOT/core/runtime',
                    place + '/generated.c', place + '/host.c', place + '/observer.c', '-o', binary])
                assert modes[mode] == intended
                for index, case in enumerate(intended):
                    observed = json.loads(command(name + '-' + mode + '-case-' + str(index), [binary, *map(str, case['inputs'])])['stdout'])
                    assert observed == case and set(observed) == {'inputs', 'ok', 'words', 'host_calls'}
                    native += 1
    assert wanted == set(artifacts) and used == set(commands)
    assert (data['emitted_admissions'], data['ungranted_refusals'], data['granted_exports'],
            data['reference_rejections'], data['native_observations']) == (4, 16, 4, 4, native)
    assert native == 96
