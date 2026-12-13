"""Replay frozen staged observations from exact tool receipts, without emitting code."""
import json
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE = Path(__file__).resolve().parent
PROFILES = {'clang_O0': ['-O0'], 'clang_O2': ['-O2'],
            'sanitized': ['-O1', '-g', '-fsanitize=address,undefined',
                          '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
ENVIRONMENT = {'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'}


def validate(record, *, surface_units=False):
    assert record['status'] == 'passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['source_revision'] == record['core_tools_built_from']
    assert record['route'] == ('Core driver with public Surface units' if surface_units else 'hand-Core staged driver')
    assert record['surface_client'] is False and record['physical_adapter'] is False
    assert record['environment'] == ENVIRONMENT
    corpus = json.loads((HERE / 'cases.json').read_text())
    assert record['limits'] == corpus['limits']
    receipts = commands(record, 'label'); wanted = set(); observation_keys = set()

    def row(label, argv, code=0):
        wanted.add(label); result = receipts[label]
        assert result['argv'] == list(map(str, argv)) and result['exit_code'] == code
        if code == 0:
            passed(result)
        else:
            assert not result['stdout'] and result['stderr']
        return result

    cc = receipts['clang-version']['argv'][0]
    assert 'clang version' in row('clang-version', [cc, '--version'])['stdout'].lower()
    controls = {c['id']: c for c in corpus['policy_controls']}
    for variant in ('baseline', *controls):
        directory = '$RUNS/' + variant; path = directory + '/protocol.vive'
        if surface_units:
            query = row(variant + '-public-provider', ['$VIVE_ROOT/surface/vive', 'core-api', path,
                '--core-query', 'compiled', '--lake', '$LAKE'])
            names = {p['name'] for p in json.loads(query['stdout'])['procedures']}
            assert {'target_first', 'late_ack', 'recycle'} <= names
            assert not {'fixture_ready', 'decode_ack', 'decode_target', 'fixture_pending', 'fixture_late'} & names
            for stage, target, roles in (
                ('target', 'target_first', (['slot', 'both', 'notice'], ['slot', 'data', 'late'], ['slot', 'both'])),
                ('ack', 'late_ack', (['slot', 'late', 'notice'], ['slot', 'done'], ['slot', 'late'])),
                ('recycle', 'recycle', (['slot', 'done'], ['slot', 'next'], ['slot']))):
                prefix = variant + '-' + stage
                source = directory + '/' + stage + '.surface.vive'; unit = directory + '/' + stage + '.unit.vive'
                options = ['--core-library', path, '--core-query', 'compiled', '--lake', '$LAKE']
                check = json.loads(row(prefix + '-surface-check', ['$VIVE_ROOT/surface/vive', 'check', source, *options])['stdout'])
                assert check['status'] == 'checked' and check['functions'] == 1 and check['core_admission'] == 'not-run'
                assert json.loads(row(prefix + '-surface-api', ['$VIVE_ROOT/surface/vive', 'api', source, *options])['stdout'])['functions'] == {}
                python = receipts[prefix + '-surface-context']['argv'][0]
                assert re.fullmatch(r'python(?:\d+(?:\.\d+)*)?', Path(python).name)
                context = json.loads(row(prefix + '-surface-context', [python, '$VIVE_ROOT/surface/tools/context.py', source,
                    '--entry', 'finish_' + stage, '--format', 'structured', '--core-library', path, '--lake', '$LAKE'])['stdout'])
                contract = context['functions']['finish_' + stage]
                assert not contract['public'] and contract['source_target'] == 'core.' + target
                assert contract['bound_literals'] == ({'value': 0} if stage == 'target' else {})
                assert context['boundaries']['core_admission'] == 'not-run'
                assert contract['ordinary_exits'] == {'ok': roles[1], 'err': roles[2]}
                types = dict(slot='slice<word>', both='Read<Both>', data='buffer<word>', late='LateAck',
                    done='Settled', next='Ready', notice='Receipt<Target>' if stage == 'target' else 'Receipt<Ack>')
                expected_names = list(dict.fromkeys(sum((list(r) for r in roles), [])))
                assert [f['name'] for f in contract['roles']] == expected_names
                for field in contract['roles']:
                    assert field['core_type'] == types[field['name']]
                    assert field['anchor'] == (None if field['name'] in ('slot', 'data') else 'slot')
                    for edge, expected in zip(('entry', 'ok', 'err'), roles):
                        assert field[edge] is (field['name'] in expected)
                emitted = row(prefix + '-surface-emit', ['$VIVE_ROOT/surface/vive', 'emit-core-unit', source,
                    '--entry', 'finish_' + stage, *options, '--output', unit, '--map', directory + '/' + stage + '.map.json'])
                assert not emitted['stdout']
                row(prefix + '-unit-check', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', unit])
        row(variant + '-check', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path])
        reference = row(variant + '-reference', ['$LAKE', 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/results/Reference.lean', path, 'fixture_observe',
            *[','.join(map(str, c['inputs'])) for c in corpus['cases']]])
        observed = [json.loads(line) for line in reference['stdout'].splitlines()]
        assert observed == record['observations'][variant + '-reference']
        assert len(observed) == len(corpus['cases'])
        observation_keys.add(variant + '-reference')
        for actual, case in zip(observed, corpus['cases']):
            assert actual['ok'] is True and actual['fault'] is None and actual['inputs'] == case['inputs']
            words = actual['words']; assert len(words) == len(case['words'])
            if variant == 'baseline':
                assert words == case['words']
            else:
                control = controls[variant]; index = corpus['outputs'].index(control['required_difference'])
                assert all(a == b for i, (a, b) in enumerate(zip(words, case['words'])) if i != index)
                if case['id'] == control['case']:
                    assert words[index] != case['words'][index]
        export = row(variant + '-native-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeC', 'export', path,
            'fixture_observe', 'vive_staged_observe'])
        assert export['stdout'] == 'Generated C remains outside Git.' and export['stdout_bytes'] > 0
        for profile, flags in PROFILES.items():
            binary = directory + '/' + profile
            row(variant + '-' + profile + '-build', [cc, '-std=c11', *flags, '-I', '$VIVE_ROOT/core/runtime',
                '-I', directory, '$VIVE_ROOT/surface/tests/operations/whole_read/staged/observer.c', '-o', binary])
            actual_rows = []
            for denied in ((0, 1) if variant == 'baseline' else (0,)):
                for reference_row, case in zip(observed, corpus['cases']):
                    native = row(variant + '-' + profile + '-' + case['id'] + '-' + str(denied),
                                 [binary, *case['inputs'], denied])
                    actual = json.loads(native['stdout'])
                    expected = corpus['allocation_denial'] if denied else {
                        **corpus['native_success'], 'words': reference_row['words']}
                    assert actual == expected
                    actual_rows.append(dict(case=case['id'], denied=denied, observed=actual))
            key = variant + '-' + profile; observation_keys.add(key)
            assert record['observations'][key] == actual_rows
    refusals = []
    for case in corpus['misuse_controls']:
        path = '$RUNS/' + case['id'] + '/protocol.vive'
        diagnostic = row(case['id'] + '-check', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path], 1)['stderr']
        row(case['id'] + '-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeC', 'export', path,
                                   'fixture_observe', 'vive_staged_observe'], 1)
        refusals.append(dict(id=case['id'], diagnostic=diagnostic))
    assert record['refusals'] == refusals
    assert record['counts'] == dict(reference=8, native=48, mutant_reference=16, mutant_native=48)
    assert set(record['observations']) == observation_keys and set(receipts) == wanted
