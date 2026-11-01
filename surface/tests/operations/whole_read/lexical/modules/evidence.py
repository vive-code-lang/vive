"""Retain actual public receipts; never substitute an internal admission route."""
from copy import deepcopy
import json
from pathlib import Path
import re

from surface.tests.retained_evidence.test_operation_lexical_module_evidence import module_replay
from surface.tests.operations.whole_read.lexical.evidence import source_contract, validate
from surface.tests.retained_evidence.test_operation_lexical_provider_edits import validate as validate_edits
from surface.tests.operations.retire.evidence import commands, passed

ROOT = Path(__file__).resolve().parents[6]
HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads((ROOT / path).read_text())


def replace_commands(record, patch):
    old = {c['label']: c for c in record['commands']}
    assert len(old) == len(record['commands'])
    assert all(n.endswith('-public-refusal') for n in patch['remove_commands'])
    for name in patch['remove_commands']: del old[name]
    for row in patch['append_commands']:
        assert row['label'] not in old
        old[row['label']] = row
    assert len(patch['command_order']) == len(old) and set(patch['command_order']) == set(old)
    record['commands'] = [old[name] for name in patch['command_order']]


def expand(data):
    assert data['status'] == 'passed'
    assert re.fullmatch('[0-9a-f]{40}', data['source_and_tools'])
    module = read(data['module_base']); direct = read(module['base_report'])
    records = {}
    assert [r['profile'] for r in data['profiles']] == ['selector', 'explicit']
    for row in [*data['profiles'], dict(data['provider_edits'], profile='edits')]:
        name = row['profile']
        record = (read(data['provider_base']) if name == 'edits' else
                  module_replay(next(r for r in module['profiles'] if r['profile'] == name), direct))
        record.update(source_revision=data['source_and_tools'], core_tools_built_from=data['source_and_tools'],
                      route='normal public CLI', public_admission=True)
        for contract in record['contracts'].values():
            contract.pop('experimental'); contract.update(data['public_contract_fields'])
        replace_commands(record, row)
        if name == 'edits': validate_edits(record, public_source=True)
        else:
            receipts = {c['label']: c for c in record['commands']}
            record.update(module_profile='private-lexical-operation-continuation', context_locations=True,
                module_snapshot=dict(api=json.loads(receipts['baseline-api']['stdout']), contexts={
                    mode: json.loads(receipts['baseline-context-' + mode]['stdout']) for mode in ('structured', 'source', 'auto')}))
            validate(record, source='selector' if name == 'selector' else 'explicit-exits', public_source=True)
            assert row['emitted_c_equal_bytes'] == {c['label'].removesuffix('-export'): c['stdout_bytes']
                for c in record['commands'] if c['label'].endswith('-export')}
        records[name] = record
    return records


def validate_tools(record):
    corpus = json.loads((HERE / 'public-cases.json').read_text())
    scope = json.loads((HERE / 'cases.json').read_text())
    source_cases = json.loads((HERE.parent / 'source/cases.json').read_text())
    assert record['status'] == 'passed' and record['public_admission'] is True
    assert record['phase'] == 'admission' and record['route'] == 'normal public CLI'
    assert record['source_revision'] == record['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['working_changes'] == [] and not record['physical_adapter'] and not record['native_execution']
    assert record['limits'] == corpus['limits']
    receipts = commands(record, 'label'); wanted = set()

    def row(label, argv, expected=0):
        wanted.add(label); item = receipts[label]; assert item['argv'] == argv
        if expected == 0: passed(item)
        else: assert item['exit_code'] == expected and not item['stdout'] and item['stderr']
        return item

    def cli(action, path, *extra):
        return ['$VIVE_ROOT/surface/vive', action, path, *extra, '--core-library', '$RUNS/provider.vive',
                '--core-query', 'compiled', '--lake', '$LAKE']

    query = json.loads(row('provider', ['$VIVE_ROOT/surface/vive', 'core-api', '$RUNS/provider.vive',
        '--core-query', 'compiled', '--lake', '$LAKE'])['stdout'])
    original = read('docs/research/results/operation-lexical-source-selector.json')
    assert query == json.loads(next(c['stdout'] for c in original['commands'] if c['label'] == 'baseline-query'))
    assert [c['id'] for c in record['cases']] == corpus['positive']
    for case in record['cases']:
        name = case['id']; directory = '$RUNS/' + name; path = directory + '/candidate.vive'
        checked = json.loads(row(name + '-check', cli('check', path))['stdout'])
        assert checked == dict(status='checked', profile='scalar-0', functions=1, core_admission='not-run',
                               private_unit_profile=corpus['profile'])
        assert json.loads(row(name + '-api', cli('api', path))['stdout'])['functions'] == {}
        assert row(name + '-emit', cli('emit-core-unit', path, '--entry', 'finish', '--output', directory + '/unit.vive',
                   '--map', directory + '/map.json'))['stdout'] == ''
        row(name + '-core', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', directory + '/unit.vive'])
        contract = case['contract']
        source_contract(contract, query, case['source_map'], name, public_source=True)
        assert contract['admission'] == corpus['profile']
        text = (HERE.parent / 'source' / (name + '.vive')).read_text()
        assert contract['declaration'] == text.split(';', 1)[1].strip()
        for mode in corpus['context_formats']:
            context = json.loads(row(name + '-context-' + mode, ['$VIVE_ROOT/.venv/bin/python',
                '$VIVE_ROOT/surface/tools/context.py', path, '--entry', 'finish', '--core-library',
                '$RUNS/provider.vive', '--lake', '$LAKE', '--format', mode])['stdout'])
            assert context.get('functions', context.get('operation_contracts'))['finish'] == contract
            assert context['boundaries']['core_admission'] == 'not-run'
            assert 'libraries unbound' in context['boundaries']['revision']
    expected_refusals = []
    def refuse(label, argv, code):
        result = json.loads(row(label, argv, 2)['stderr'])
        assert result['diagnostic']['code'] == code
        expected_refusals.append(dict(id=label, diagnostic=result['diagnostic']))
    for case in corpus['closed_tools']:
        refuse('tool-' + case['command'], cli(case['command'], '$RUNS/candidate.vive', '--entry', case['entry'],
            '--output', '$RUNS/forbidden-' + case['command']), case['code'])
    refuse('shared-export', cli('emit-core-export', '$RUNS/candidate.vive', '--entry', 'finish', '--calls', 'shared',
        '--output', '$RUNS/forbidden-shared'), 'S_ENTRY')
    scalar = json.loads(row('scalar-edit', ['$VIVE_ROOT/.venv/bin/python', '$VIVE_ROOT/surface/tools/edit.py',
        'inspect', '$RUNS/candidate.vive', '--entry', 'finish'], 2)['stderr'])
    assert scalar['code'] == 'E_ENTRY'; expected_refusals.append(dict(id='scalar-edit', code='E_ENTRY'))
    refuse('missing-provider', ['$VIVE_ROOT/surface/vive', 'check', '$RUNS/candidate.vive'], 'S_LIBRARY')
    for prefix, cases in [('source-', source_cases['negative']), ('scope-', scope['scope_refusals']),
                          ('import-', scope['import_refusals'])]:
        for case in cases: refuse(prefix + case['id'], cli('check', '$RUNS/candidate.vive'), case['code'])
    assert record['refusals'] == expected_refusals
    assert set(receipts) == wanted and len(wanted) == 54
