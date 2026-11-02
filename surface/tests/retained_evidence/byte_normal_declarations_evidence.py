"""Check that Core declaration failures never impersonate Source binding tests."""
import json
from pathlib import Path
import re

from .byte_normal_evidence import base
from surface.tests.retained_evidence.core_source import admitted

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/borrowed-bytes/admission'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def validate(data):
    base(data, 'normal-source-byte-declarations-v1')
    corpus = json.loads((HERE / 'declarations.json').read_text())
    assert data['declaration_freeze'] == '28755b23b8cb8bb3bddf4c1ed194d183893a1e58'
    commands = {c['label']: c for c in data['commands']}
    cases = {c['id']: c for c in data['cases']}
    interfaces = {c['id']: c for c in data['interfaces']}
    assert len(commands) == len(data['commands']) == 118
    assert len(cases) == len(data['cases']) == 16 and len(interfaces) == len(data['interfaces']) == 10
    used, wanted = set(), set()

    def command(label, argv, code=0):
        row = commands[label];used.add(label)
        assert row['argv'] == argv and row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    command('lean-version', ['$LAKE', 'env', 'lean', '--version'])
    for row in corpus['cases']:
        wanted.add(row['id'])
        case = cases[row['id']]
        directory = '$RUNS/' + row['id']
        source, provider = directory + '/source.vive', directory + '/provider.vive'
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']
        assert case['provider'] == row['provider'] and case['refusal_layer'] == row['refusal_layer']
        assert case['source_after'] == (ROOT / corpus['source']).read_text()
        assert case['mode'] == 0o640 and case['partial_products'] is False
        assert command(row['id'] + '-provider-check', [CORE + 'vive', 'check', provider], row['core_exit']) == case['core_reply']
        if not row['core_exit']:
            interface = json.loads(command(row['id'] + '-provider-query', [CORE + 'declarations', provider]))
            assert interfaces[row['id']] == dict(id=row['id'], interface=interface, provider=row['provider'])
        else:
            assert row['id'] not in interfaces and row['diagnostic'] == 'S_CORE_REJECTED'
        for action in ('check', 'api', 'context', 'inline', 'shared'):
            if action == 'context':
                argv = ['$VIVE_ROOT/.venv/bin/python', '$VIVE_ROOT/surface/tools/context.py', source,
                        '--entry', corpus['entry'], '--format', 'structured', *common]
            elif action in ('inline', 'shared'):
                argv = ['$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', corpus['entry'],
                    '--calls', action, '--output', directory + '/' + action + '.vive',
                    '--map', directory + '/' + action + '.map.json', *common]
            else:
                argv = ['$VIVE_ROOT/surface/vive', action, source,
                        *(['--entry', corpus['entry']] if action == 'api' else []), *common]
            output = command(row['id'] + '-' + action, argv, row['source_exit'])
            reply = json.loads(output) if row['source_exit'] or action not in ('inline', 'shared') else output
            assert reply == case['replies'][action]
            if row['source_exit']:
                assert reply['diagnostic']['code'] == row['diagnostic']
            elif action in ('inline', 'shared'):
                assert output == ''
                assert admitted( command(row['id'] + '-' + action + '-Core-check',
                    [CORE + 'vive', 'check', directory + '/' + action + '.vive']))
        if row['core_exit'] == 0 and row['source_exit']:
            reply = json.loads(command(row['id'] + '-repair', ['$VIVE_ROOT/surface/vive', 'edit', 'inspect', source,
                '--entry', corpus['entry'], *common]))
            assert reply == case['replies']['repair']
            assert reply['validation'] == 'surface-check-failed' and reply['core_admission'] == 'not-run'
            assert reply['diagnostic']['code'] == 'S_LIBRARY'
    assert wanted == set(cases) and used == set(commands)
    assert all(data[k] == v for k, v in corpus['expected'].items())
