"""Validate the frozen closed normal-tool baseline without granting admission."""
import json
from pathlib import Path
import re
from surface.tests.retained_evidence.core_source import admitted

HERE = Path(__file__).resolve().parent
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    assert data['status'] == 'passed' and data['route'] == 'closed-normal-word-tools-v1'
    assert data['source_dirty'] is False and data['normal_admission'] is False
    assert data['contract_freeze'] == 'bfb16fa1' and data['corpus_freeze'] == '3ee094f8'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    contract = json.loads((HERE / 'tools.json').read_text())
    corpus = json.loads((HERE / 'faults.json').read_text())['families']
    commands = {r['label']: r for r in data['commands']}
    modules = {r['family']: r for r in data['modules']}
    assert len(commands) == len(data['commands']) == 162
    assert len(modules) == len(data['modules']) == 16 and set(modules) == {f['id'] for f in corpus}
    used = set()

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    command('python-version', ['$VIVE_ROOT/.venv/bin/python', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    counts = dict(tool_operations=0, refusals=0, semantic_failure_inspections=0,
                  core_projections=0, provider_checks=0, provider_queries=0)
    for family in corpus:
        name = family['id']
        directory = '$RUNS/' + name
        source, provider = directory + '/source.vive', directory + '/provider.vive'
        module = modules[name]
        assert module['provider'] == family['provider']
        assert module['source_before'] == module['source_after'] == family['source']
        assert module['source_mode_before'] == module['source_mode_after'] == 0o640
        checked = command(name + '-provider-check', [CORE + 'vive', 'check', provider])
        assert admitted( checked)
        counts['provider_checks'] += 1
        interface = json.loads(command(name + '-provider-query', [CORE + 'declarations', provider]))
        assert module['interface'] == interface and [p['name'] for p in interface['procedures']] == ['deliver']
        counts['provider_queries'] += 1
        assert [r['action'] for r in module['replies']] == [r['id'] for r in contract['routes']]
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        inspected = None
        for rule, row in zip(contract['routes'], module['replies']):
            action = rule['id']
            if action in ('check', 'api'):
                argv = ['$VIVE_ROOT/surface/vive', action, source, *(['--entry', 'run'] if action == 'api' else []), *common]
            elif action == 'context':
                argv = ['$VIVE_ROOT/.venv/bin/python', '$VIVE_ROOT/surface/tools/context.py', source,
                        '--entry', 'run', '--format', 'structured', *common]
            elif action in ('inline', 'shared'):
                product = directory + '/' + action + '.vive'
                argv = ['$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                        '--output', product, '--map', product.removesuffix('.vive') + '.map.json', *common]
            elif action in ('edit-inspect', 'edit-apply'):
                argv = ['$VIVE_ROOT/surface/vive', 'edit', 'inspect' if action == 'edit-inspect' else 'apply',
                        source, '--entry', 'run', *common]
                if action == 'edit-apply':
                    argv += ['--expect', inspected['revision'], '--body-file', directory + '/body.txt']
            else:
                assert action == 'core-api'
                argv = ['$VIVE_ROOT/surface/vive', 'core-api', provider, '--select', 'deliver', '--core-query', 'compiled', '--lake', '$LAKE']
            reply = json.loads(command(name + '-' + action, argv, rule['exit_code']))
            assert row['reply'] == reply
            counts['tool_operations'] += 1
            if rule['exit_code']:
                assert reply['status'] == rule['status'] and reply['diagnostic']['code'] == rule['diagnostic']
                counts['refusals'] += 1
            elif action == 'edit-inspect':
                assert reply['validation'] == 'surface-check-failed' and reply['diagnostic']['code'] == 'S_LIBRARY'
                assert reply['core_admission'] == 'not-run'
                assert reply['body'] == ('{ return deliver(mode); }' if family['inputs'] else '{ return deliver(); }')
                assert reply['revision_scope'] == 'surface-source-graph-and-core-provider-closure'
                assert all(re.fullmatch('[0-9a-f]{40}', reply[k]) for k in ('revision', 'provider_revision'))
                inspected = reply
                counts['semantic_failure_inspections'] += 1
            else:
                assert action == 'core-api' and reply == interface
                counts['core_projections'] += 1
            assert row['source_unchanged'] is True and row['source_mode'] == 0o640
            assert row['absent_products'] == [directory + '/' + mode + suffix
                for mode in ('inline', 'shared') for suffix in ('.vive', '.map.json')]
    assert used == set(commands)
    for name, count in counts.items():
        assert data[name] == contract['planned'][name] == count
