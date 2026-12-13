"""Check normal declaration admission and unchanged singleton refusal literals."""
from surface.tests.retained_evidence.core_source import declarations, frozen
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    assert data['status'] == 'passed' and data['route'] == 'normal-word-declaration-neighbors-v1'
    assert data['source_dirty'] is False and data['normal_loader_candidate'] is True and data['qualified_release'] is False
    assert data['declaration_freeze'] == 'e18e9f34' and data['base_contract_freeze'] == 'fb5e040c'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    corpus = json.loads((HERE / 'declarations.json').read_text())['cases']
    singletons = HERE.parent.parent / 'singletons'
    original = frozen(data['base_contract_freeze'], singletons / 'program.vive')
    singleton_provider = declarations(frozen(data['base_contract_freeze'], singletons / 'library.vive'))
    rejected = json.loads((singletons / 'cases.json').read_text())['rejected']
    commands = {r['label']: r for r in data['commands']}
    assert len(commands) == len(data['commands']) == 164
    ordinary = {r['id']: r for r in data['cases'] if not r['id'].startswith('singleton-')}
    assert set(ordinary) == {r['id'] for r in corpus} and len(data['cases']) == 36
    artifacts = {(r['case'], r['calls']): r for r in data['artifacts']}
    assert len(artifacts) == len(data['artifacts']) == 6
    used, wanted, counts = set(), set(), dict(accepted_tools=0, refused_tools=0, singleton_refusals=0)

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    command('python-version', ['$VIVE_ROOT/.venv/bin/python', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    for case in corpus:
        name = case['id']
        directory = '$RUNS/' + name
        source, provider = directory + '/source.vive', directory + '/provider.vive'
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        record = ordinary[name]
        assert record['source'] == case['source'] and record['provider'] == case['provider']
        command(name + '-provider-check', [CORE + 'vive', 'check', provider])
        assert record['interface'] == json.loads(command(name + '-declarations', [CORE + 'declarations', provider]))
        assert [r['action'] for r in record['routes']] == ['check', 'api', 'inline', 'shared']
        accepted = case['internal_expected'] == 'accepted'
        for row in record['routes']:
            action = row['action']
            product, mapping = directory + '/' + action + '.vive', directory + '/' + action + '.map.json'
            argv = ['$VIVE_ROOT/surface/vive', action if action in ('check', 'api') else 'emit-core-export', source]
            if action == 'api':
                argv += ['--entry', 'run']
            elif action in ('inline', 'shared'):
                argv += ['--entry', 'run', '--calls', action, '--output', product, '--map', mapping]
            reply = command(name + '-' + action, [*argv, *common], 0 if accepted else 2)
            assert row['reply'] == ('' if accepted and action in ('inline', 'shared') else json.loads(reply))
            assert row['outputs_present'] is (accepted and action in ('inline', 'shared'))
            assert row['mapping_present'] is (accepted and action in ('inline', 'shared'))
            if accepted:
                counts['accepted_tools'] += 1
                if action == 'check':
                    assert row['reply']['status'] == 'checked' and row['reply']['core_admission'] == 'not-run'
                elif action == 'api':
                    assert row['reply']['functions']['run']['result'] == 'Answer'
                else:
                    wanted.add((name, action))
                    artifact = artifacts[name, action]
                    assert artifact['source'] == case['source'] and artifact['provider'] == case['provider']
                    assert artifact['core'] and artifact['mappings']['mappings']
                    command(name + '-' + action + '-Core-check', [CORE + 'vive', 'check', product])
            else:
                counts['refused_tools'] += 1
                assert row['reply']['status'] == 'rejected'
                assert row['reply']['diagnostic']['code'] == case['internal_expected']
    for case in rejected:
        name = 'singleton-' + case['name']
        directory = '$RUNS/' + name
        source, provider = directory + '/source.vive', directory + '/provider.vive'
        target = case['source'].split('(', 1)[0]
        line = next(s for s in original.splitlines() if s.startswith(target + '('))
        expected_source = original.replace(line, case['source'], 1)
        rows = [r for r in data['cases'] if r['id'] == name]
        assert [r['action'] for r in rows] == ['check', 'inline', 'shared']
        for row in rows:
            action = row['action']
            argv = ['$VIVE_ROOT/surface/vive', 'check' if action == 'check' else 'emit-core-export', source]
            if action != 'check':
                argv += ['--entry', 'none', '--calls', action, '--output', directory + '/' + action + '.vive',
                         '--map', directory + '/' + action + '.map.json']
            reply = json.loads(command(name + '-' + action, [*argv, '--core-library', provider,
                '--core-query', 'compiled', '--lake', '$LAKE'], 2))
            assert row['reply'] == reply and reply['diagnostic']['code'] == 'S_LIBRARY'
            assert row['source'] == expected_source and declarations(row['provider']) == singleton_provider
            assert row['output_publications'] == 0
            counts['singleton_refusals'] += 1
    assert wanted == set(artifacts) and used == set(commands)
    assert data['provider_admissions'] == data['actual_queries'] == 24
    assert counts == dict(accepted_tools=12, refused_tools=84, singleton_refusals=12)
    assert all(data[k] == v for k, v in counts.items())
