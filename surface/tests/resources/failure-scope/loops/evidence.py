"""Keep explicit loop controls tied to literal histories and actual processes."""
import json
import re

from .controls import MODES, corpus, reference_expected


def validate(data):
    assert data['status'] == 'passed' and data['source_dirty'] is False
    assert data['route'] == 'ordinary-explicit-reader-policy-controls-v1'
    for name in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[name])
    suite = data.get('source_suite', 'baseline')
    freezes = dict(reader='bc8d751', scalar_policies='170ad41e', explicit_sources='a03c7cd6')
    if suite != 'baseline':
        assert suite == 'malformed-cleanup'
        freezes['malformed_cleanup'] = '6f107211'
    assert data['oracle_freezes'] == freezes
    commands = {c['label']: c for c in data['commands']}
    assert len(commands) == len(data['commands'])
    for label, row in commands.items():
        assert 'outcome' not in row
        if label.startswith('normal-closed-'):
            assert row['exit_code'] == 2 and not row['stdout']
            diagnostic = json.loads(row['stderr'])['diagnostic']
            assert diagnostic['code'] == 'S_SCOPE' and 'loops' in diagnostic['message']
        else:
            assert row['exit_code'] == 0 and not row['stderr']
    assert {k for k in commands if k.startswith('normal-closed-')} == {
        'normal-closed-keep', 'normal-closed-replace'}
    cases = {policy: {c['id']: c for c in rows} for policy, rows in corpus(suite).items()}
    seen = set()
    for row in data['runs']:
        receiver, policy, strategy, name = (row[k] for k in ('receiver', 'policy', 'strategy', 'case'))
        assert strategy in ('inline', 'shared')
        case = cases[policy][name]
        prefix = policy + '-' + strategy
        if receiver == 'reference':
            mode = 'reference'
            label = prefix + '-' + name
            actual = json.loads(commands[label + '-reference']['stdout'])
            wanted = reference_expected(case)
            assert commands[label + '-reference']['argv'][1:5] == [
                'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/results/Reference.lean']
        else:
            assert receiver == 'native'
            mode = row['mode']
            assert mode in MODES
            label = prefix + '-' + case['entry']
            build = commands[label + '-' + mode + '-build']['argv']
            assert build[1:2+len(MODES[mode])] == ['-std=c11', *MODES[mode]]
            assert build[-4:-2] == ['$RUNS/native/' + label + '/generated.c',
                                   '$VIVE_ROOT/surface/tests/resources/failure-scope/loops/observer.c']
            grant = commands[label + '-export']['argv']
            assert grant[-2:] == ['--trust-foreign-module',
                                 '$VIVE_ROOT/surface/tests/resources/loops/provider.vive']
            actual = json.loads(commands[prefix + '-' + mode + '-' + name]['stdout'])
            wanted = case['expected']
        assert row['observed'] == actual == wanted
        emission = commands[label + '-emit']['argv']
        assert emission[:3] == ['$VIVE_ROOT/surface/vive', 'emit-core-export',
            '$VIVE_ROOT/surface/tests/resources/failure-scope/loops/manual-' + policy + '.vive']
        assert emission[emission.index('--calls')+1] == strategy
        assert emission[emission.index('--entry')+1] == case['entry']
        assert commands[label + '-check']['argv'] == [
            '$VIVE_ROOT/core/.lake/build/bin/vive', 'check', emission[-1]]
        key = (receiver, policy, strategy, mode, name)
        assert key not in seen
        seen.add(key)
    wanted = {(receiver, policy, strategy, mode, name) for policy, rows in cases.items()
        for strategy in ('inline', 'shared') for name in rows
        for receiver, modes in [('reference', ['reference']), ('native', MODES)] for mode in modes}
    assert seen == wanted
    total = sum(map(len, cases.values())) * 2
    assert data['reference_observations'] == total and data['native_observations'] == total * 3
    controls = set()
    for row in data['controls']:
        assert row['id'] == 'opposite-policy' and row['admitted'] and row['detected']
        strategy, mode = row['strategy'], row['mode']
        for policy in ('keep', 'replace'):
            actual = json.loads(commands[policy + '-' + strategy + '-' + mode + '-read-and-close-errors']['stdout'])
            assert row[policy] == actual == cases[policy]['read-and-close-errors']['expected']
        key = (strategy, mode)
        assert key not in controls
        controls.add(key)
    assert controls == ({(s, m) for s in ('inline', 'shared') for m in MODES} if suite == 'baseline' else set())
