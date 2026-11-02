"""Check the literal closed byte boundary without granting Source admission."""
import json
from pathlib import Path
import re
from surface.tests.retained_evidence.core_source import admitted

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / 'surface/tests/libraries/borrowed-bytes/admission/closed.json'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    assert data['status'] == 'passed' and data['route'] == 'closed-normal-byte-tools-v1'
    assert data['source_dirty'] is False and data['normal_byte_admission'] is False
    assert data['runtime_execution'] == 'not-run'
    assert data['contract_freeze'] == 'fa0b40a2ab1a71ea1f3b9eca97b057343e68b10b'
    for name in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[name])
    corpus = json.loads(CORPUS.read_text())
    commands = {c['label']: c for c in data['commands']}
    cases = {(c['form'], c['action']): c for c in data['cases']}
    assert len(commands) == len(data['commands']) == 20
    assert len(cases) == len(data['cases']) == 16
    assert data['provider'].startswith('# SPDX-License-Identifier: LGPL-2.1-or-later\n')
    provider = '$VIVE_ROOT/' + corpus['library']
    used, wanted = set(), set()

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        used.add(label)
        row = commands[label]
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    command('python-version', ['$VIVE_ROOT/.venv/bin/python', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    checked = command('provider-check', [CORE + 'vive', 'check', provider])
    assert admitted( checked)
    interface = json.loads(command('provider-query', [CORE + 'declarations', provider]))
    assert interface == data['interface']
    selected, = [p for p in interface['procedures'] if p['name'] == corpus['query_contract']['name']]
    assert all(selected[k] == v for k, v in corpus['query_contract'].items())
    counts = dict(tool_operations=0, refusals=0, repair_inspections=0, checked_queries=0)
    for form, source_text in corpus['sources'].items():
        directory = '$RUNS/' + form
        source, body = directory + '/source.vive', directory + '/body.txt'
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        inspection = None
        for rule in corpus['routes']:
            action = rule['id']
            wanted.add((form, action))
            product, mapping = directory + '/' + action + '.vive', directory + '/' + action + '.map.json'
            if action == 'context':
                argv = ['$VIVE_ROOT/.venv/bin/python', '$VIVE_ROOT/surface/tools/context.py', source,
                        '--entry', 'run', '--format', 'structured', *common]
            elif action in ('inline', 'shared'):
                argv = ['$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                        '--output', product, '--map', mapping, *common]
            elif action in ('inspect', 'apply'):
                argv = ['$VIVE_ROOT/surface/vive', 'edit', action, source, '--entry', 'run', *common]
                if action == 'apply':
                    revision = inspection['revision'] if 'revision' in inspection else '0' * 40
                    argv += ['--expect', revision, '--body-file', body]
            elif action == 'core-api':
                argv = ['$VIVE_ROOT/surface/vive', 'core-api', provider, '--select', selected['name'],
                        '--core-query', 'compiled', '--lake', '$LAKE']
            else:
                argv = ['$VIVE_ROOT/surface/vive', action, source, *(['--entry', 'run'] if action == 'api' else []), *common]
            code = rule['closed_exit'] if form == 'root' else rule['window_exit']
            reply = json.loads(command(form + '-' + action, argv, code))
            row = cases[form, action]
            assert row['reply'] == reply
            assert row['source_before'] == row['source_after'] == source_text
            assert row['source_mode'] == 0o640 and row['edit_temporaries'] == 0
            assert row['absent_products'] == [product, mapping]
            counts['tool_operations'] += 1
            if action == 'core-api':
                assert reply == {**interface, 'procedures': [selected]}
                counts['checked_queries'] += 1
            elif code == 0:
                assert form == 'root' and action == 'inspect'
                assert reply['validation'] == 'surface-check-failed' and reply['core_admission'] == 'not-run'
                assert reply['diagnostic']['code'] == 'S_RESOURCE'
                assert re.fullmatch('[0-9a-f]{40}', reply['revision'])
                counts['repair_inspections'] += 1
            else:
                assert reply['status'] == 'rejected'
                assert reply['diagnostic']['code'] == rule[form + '_expected']
                counts['refusals'] += 1
            if action == 'inspect':inspection = reply
    assert used == set(commands) and wanted == set(cases)
    assert counts == {k: corpus['expected'][k if k != 'tool_operations' else 'operations'] for k in counts}
    assert all(data[k] == v for k, v in counts.items())
