"""Validate retained public-tool receipts against the frozen admission corpus."""
import json
import re
from pathlib import Path

from surface.tests.operations.body_evidence import validate_source as legacy_source
from surface.tests.operations.retire.evidence import commands, passed

HERE = Path(__file__).resolve().parent


def validate_source(record):
    assert record['status'] == 'passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['source_revision'] == record['core_tools_built_from']
    assert record['route'] == 'normal public CLI' and record['public_admission'] is True
    assert record['phase'] == 'admission'
    corpus = json.loads((HERE / 'public-cases.json').read_text())
    receipts = commands(record, 'label'); wanted = set()

    def receipt(label, argv, code=0):
        wanted.add(label); row = receipts[label]
        assert row['argv'] == argv and row['exit_code'] == code
        if code == 0:
            passed(row)
        else:
            assert not row['stdout'] and row['stderr']
        return row

    def cli(label, action, name, *extra, code=0):
        base = '$RUNS/' + name
        return receipt(label, ['$VIVE_ROOT/surface/vive', action, base + '/client.vive',
            *extra, '--core-library', base + '/protocol.vive', '--core-query', 'compiled',
            '--lake', '$LAKE'], code)

    assert [c['id'] for c in record['cases']] == [c['id'] for c in corpus['positive']]
    for actual, expected in zip(record['cases'], corpus['positive']):
        name = expected['id']; base = '$RUNS/' + name
        query = receipt(name + '-provider', ['$VIVE_ROOT/surface/vive', 'core-api',
            base + '/protocol.vive', '--core-query', 'compiled', '--lake', '$LAKE'])
        names = {p['name'] for p in json.loads(query['stdout'])['procedures']}
        assert {'late_ack', 'recycle', 'close_ready'} <= names
        assert not {'fixture_ready', 'decode_ack', 'decode_target'} & names
        check = json.loads(cli(name + '-check', 'check', name)['stdout'])
        assert check['private_unit_profile'] == corpus['profile'] and check['core_admission'] == 'not-run'
        assert json.loads(cli(name + '-api', 'api', name)['stdout'])['functions'] == {}
        emitted = cli(name + '-emit', 'emit-core-unit', name, '--entry', 'finish',
                      '--output', base + '/unit.vive', '--map', base + '/map.json')
        assert not emitted['stdout']
        receipt(name + '-core', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', base + '/unit.vive'])
        contract = actual['contract']
        for mode in corpus['tools']['context']:
            label = name + '-context-' + mode
            python = receipts[label]['argv'][0]
            assert re.fullmatch(r'python(?:\d+(?:\.\d+)*)?', Path(python).name)
            row = receipt(label, [python, '$VIVE_ROOT/surface/tools/context.py', base + '/client.vive',
                '--entry', 'finish', '--format', mode, '--core-library', base + '/protocol.vive', '--lake', '$LAKE'])
            context = json.loads(row['stdout'])
            assert context.get('functions', context.get('operation_contracts'))['finish'] == contract
            assert context['validation'] == 'surface-check-passed'
            assert context['boundaries']['core_admission'] == 'not-run'
            assert 'libraries unbound' in context['boundaries']['revision']
        assert not contract['public'] and not contract.get('experimental', False)
        assert contract['admission'] == corpus['profile'] and contract['source_form'] == 'continuation'
        assert contract['body'] == 'private operation continuations'
        assert contract['bound_literals'] == expected['literals']
        assert contract['result_fields'] == expected['result_fields']
        assert contract['identity_forwarded_exits'] == expected['identity']
        assert contract['ordinary_exits'] == {e: expected[e] for e in ('ok', 'err')}
        order = list(dict.fromkeys(expected['entry'] + expected['ok'] + expected['err']))
        assert [f['name'] for f in contract['roles']] == order
        types = {'slot': 'slice<word>', 'both': 'Read<Both>', 'late': 'LateAck', 'ready': 'Ready',
                 'notice': 'Receipt<Target>' if name == 'literal-exchange' else 'Receipt<Ack>'}
        for field in contract['roles']:
            role = field['name']; ty = types.get(role, 'word')
            assert field['core_type'] == ty
            assert field['anchor'] == ('slot' if role in ('both', 'late', 'ready', 'notice') else None)
            for edge in ('entry', 'ok', 'err'):
                assert field[edge] is (role in expected[edge])
        source = (HERE / expected['source']).read_text()
        assert contract['declaration'] == source.split(';', 1)[1].strip()
        maps = actual['source_map']
        assert [m['core_line'] for m in maps] == list(range(4, 4 + len(maps)))
        assert all(m['source'] == 'client.vive' and 0 < m['line'] <= len(source.splitlines())
                   and 0 < m['column'] <= len(source.splitlines()[m['line']-1]) for m in maps)

    boundaries = {}
    for action in ('api', 'emit-core', 'emit-core-export', 'run', 'build', 'emit-core-unit'):
        entry = 'missing' if action == 'emit-core-unit' else 'finish'
        extra = ['--output', '$RUNS/forbidden.vive'] if action in ('emit-core-export', 'emit-core-unit', 'build') else []
        row = cli('tool-' + action, action, 'inferred', '--entry', entry, *extra, code=2)
        diagnostic = json.loads(row['stderr'])['diagnostic']
        assert diagnostic['code'] == ('S_OPERATION' if action == 'emit-core-unit' else 'S_ENTRY')
        boundaries[action] = diagnostic
    row = cli('tool-shared-export', 'emit-core-export', 'inferred', '--entry', 'finish',
              '--calls', 'shared', '--output', '$RUNS/forbidden-shared.vive', code=2)
    boundaries['emit-core-export-shared'] = json.loads(row['stderr'])['diagnostic']
    assert boundaries['emit-core-export-shared']['code'] == 'S_ENTRY'
    row = receipt('tool-import-unit', ['$VIVE_ROOT/surface/vive', 'check', '$RUNS/imported/root.vive',
        '--core-library', '$RUNS/inferred/protocol.vive', '--core-query', 'compiled', '--lake', '$LAKE'], 2)
    boundaries['import-unit'] = json.loads(row['stderr'])['diagnostic']
    assert boundaries['import-unit']['code'] == 'S_OPERATION'
    python = receipts['tool-scalar-edit']['argv'][0]
    row = receipt('tool-scalar-edit', [python, '$VIVE_ROOT/surface/tools/edit.py', 'inspect',
                                     '$RUNS/inferred/client.vive', '--entry', 'finish'], 2)
    assert json.loads(row['stderr'])['code'] == 'E_ENTRY'
    assert record['boundaries'] == [dict(tool=k, diagnostic=v) for k, v in boundaries.items()] + [
        dict(tool='scalar-body-edit', code='E_ENTRY')]
    python = receipts['legacy-public']['argv'][0]
    receipt('legacy-public', [python, '$VIVE_ROOT/surface/tests/operations/composition/public_check.py',
        '--lake', '$LAKE', '--artifacts', '$RUNS/legacy'])
    legacy_source(record['legacy'])
    assert record['legacy']['source_revision'] == record['source_revision']
    assert set(receipts) == wanted
