"""Validate actual normal commands, editor envelopes and dependency witnesses."""
import json
from pathlib import Path
import re
from .byte_normal_evidence import api_identity, base
from surface.tests.retained_evidence.core_source import admitted

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/borrowed-bytes/admission'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'


def literal_body(source, entry):
    start = source.index('{', source.index('pub ' + entry + '('))
    depth = 0
    for index in range(start, len(source)):
        depth += (source[index] == '{') - (source[index] == '}')
        if depth == 0:
            return source[start:index + 1]
    raise AssertionError('unclosed frozen body')


def validate(data):
    corpus = json.loads((HERE / 'candidate.json').read_text())
    correction = json.loads((HERE / 'candidate-corrections.json').read_text())
    contract = json.loads((HERE / 'normal-tools.json').read_text())
    base(data, 'normal-source-byte-tools-v1')
    commands = {c['label']: c for c in data['commands']}
    cases = {c['id']: c for c in data['cases']}
    products = {p['subject']: p for p in data['products']}
    assert len(commands) == len(data['commands']) == 286
    assert len(cases) == len(data['cases']) == 23
    assert len(products) == len(data['products']) == 32
    used, wanted, wanted_products = set(), set(), set()

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        row = commands[label]
        used.add(label)
        assert row['argv'] == argv and row['cwd'] == cwd
        assert row['exit_code'] == code and 'outcome' not in row
        assert not (row['stdout'] if code else row['stderr'])
        return row['stdout'] if code == 0 else row['stderr']

    def common(provider):
        return [] if provider is None else ['--core-library', provider, '--core-query', 'compiled', '--lake', '$LAKE']

    def cli(label, actions, source, provider=None, extra=(), code=0, json_reply=True):
        result = command(label, ['$VIVE_ROOT/surface/vive', *actions, source, *extra, *common(provider)], code)
        return json.loads(result) if json_reply else result

    def context(label, source, entry, provider=None, code=0):
        return json.loads(command(label, ['$VIVE_ROOT/.venv/bin/python', '$VIVE_ROOT/surface/tools/context.py',
            source, '--entry', entry, '--format', 'structured', *common(provider)], code))

    command('python-version', ['$VIVE_ROOT/.venv/bin/python', '--version'])
    command('lean-version', ['$LAKE', 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core')
    for row in corpus['accepted']:
        wanted.add(row['id'])
        case = cases[row['id']]
        directory = '$RUNS/' + row['id']
        source = directory + '/source.vive'
        provider = directory + '/provider.vive' if row['provider'] else None
        entry = ['--entry', row['entry']]
        checked = cli(row['id'] + '-check', ['check'], source, provider)
        api = cli(row['id'] + '-api', ['api'], source, provider, entry)
        selected = context(row['id'] + '-context', source, row['entry'], provider)
        assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
        assert checked['profile'] == api['profile'] == selected['profile'] == row['profile']
        assert api == case['api'] and selected == case['context']
        api_identity(api)
        if row['profile'] == 'scalar-0-readonly-bytes':
            assert api['functions'][row['entry']]['access'] == {'input': 'view'}
            assert selected['functions'][row['entry']]['parameters'][0] == ['input', 'Bytes', 'view']
        else:
            assert 'access' not in api['functions'][row['entry']]
        assert selected['validation'] == 'surface-check-passed' and selected['boundaries']['core_admission'] == 'not-run'
        original = (correction['files'] if row['id'] == correction['case'] else row['files'])['source.vive']
        body = literal_body(original, row['entry'])
        inspected = cli(row['id'] + '-inspect', ['edit', 'inspect'], source, provider, entry)
        assert inspected == case['inspection'] and inspected['body'] == body
        assert inspected['profile'] == row['profile'] and inspected['core_admission'] == 'not-run'
        assert inspected['validation'] == 'surface-check-passed'
        replacement = next(r['body'] for r in contract['replacements'] if r['id'] == row['id'])
        applied = cli(row['id'] + '-apply', ['edit', 'apply'], source, provider,
            [*entry, '--expect', inspected['revision'], '--body-file', directory + '/body.txt'])
        assert applied == case['application'] and applied['validation'] == 'surface-check-passed'
        assert applied['core_admission'] == 'not-run' and applied['revision'] != inspected['revision']
        assert re.fullmatch('[0-9a-f]{40}', applied['revision'])
        assert case['source_after'] == original.replace(body, replacement, 1)
        assert case['mode'] == contract['file_mode']
        assert cli(row['id'] + '-after-api', ['api'], source, provider, entry) == api
        after = context(row['id'] + '-after-context', source, row['entry'], provider)
        assert after == case['after_context'] and after['profile'] == row['profile']
        for state in ('', '-after'):
            selected_products = []
            for calls in ('inline', 'shared'):
                label = row['id'] + state + '-' + calls
                wanted_products.add(label)
                product, mapping = directory + '/' + label + '.vive', directory + '/' + label + '.map.json'
                assert cli(label + '-emit', ['emit-core-export'], source, provider,
                    [*entry, '--calls', calls, '--output', product, '--map', mapping], json_reply=False) == ''
                assert admitted(
                    command(label + '-Core-check', [CORE + 'vive', 'check', product]))
                p = products[label]
                assert p['map']['source'] == 'source.vive' and p['map']['mappings']
                assert all(1 <= m['core_line'] <= len(p['core'].splitlines()) for m in p['map']['mappings'])
                assert (':bytes' in p['core']) == (row['profile'] == 'scalar-0-readonly-bytes')
                selected_products.append(p)
            assert selected_products == case['after' if state else 'original']
        refused = cli(row['id'] + '-stale', ['edit', 'apply'], source, provider,
            [*entry, '--expect', inspected['revision'], '--body-file', directory + '/body.txt'], 2)
        assert refused['status'] == 'rejected' and refused['code'] == contract['stale_edit_diagnostic']
        if row['profile'] == 'scalar-0-readonly-bytes':
            bad = cli(row['id'] + '-invalid-body', ['edit', 'apply'], source, provider,
                [*entry, '--expect', applied['revision'], '--body-file', directory + '/body.txt'], 2)
            assert bad['diagnostic']['code'] == contract['bad_byte_body_diagnostic']
    for row in corpus['rejected']:
        wanted.add(row['id'])
        case = cases[row['id']]
        directory = '$RUNS/refused-' + row['id']
        source = directory + '/source.vive'
        provider = directory + '/provider.vive' if row['provider'] else None
        assert case['source_after'] == row['source'] and case['mode'] == contract['file_mode']
        assert case['partial_products'] is False and set(case['refused']) == set(contract['rejected_routes'])
        for action in contract['rejected_routes']:
            if action == 'context':
                reply = context(row['id'] + '-refused-context', source, row['entry'], provider, 2)
            elif action in ('inline', 'shared'):
                reply = cli(row['id'] + '-refused-' + action, ['emit-core-export'], source, provider,
                    ['--entry', row['entry'], '--calls', action, '--output', directory + '/' + action + '.vive',
                     '--map', directory + '/' + action + '.map.json'], 2)
            elif action == 'inspect':
                reply = cli(row['id'] + '-repair-inspect', ['edit', 'inspect'], source, provider, ['--entry', row['entry']])
                assert reply['validation'] == 'surface-check-failed' and reply['core_admission'] == 'not-run'
            else:
                reply = cli(row['id'] + '-refused-' + action, [action], source, provider,
                            ['--entry', row['entry']] if action == 'api' else (), 2)
            assert reply == case['refused'][action] and reply['diagnostic']['code'] == row['diagnostic']
    for case_id in ('no-provider-root', 'provider-root'):
        row = next(r for r in corpus['accepted'] if r['id'] == case_id)
        directory = '$RUNS/targets-' + case_id
        source = directory + '/source.vive'
        provider = directory + '/provider.vive' if row['provider'] else None
        for target in contract['unsupported_targets']:
            if provider is not None and 'with_provider' not in target:
                continue
            action = target['command']
            product, mapping = directory + '/' + action + '.out', directory + '/' + action + '.map.json'
            extra = ['--entry', row['entry'], '--output-dir', product] if action == 'emit-core-exports' else [
                '--entry', row['entry'], '--output', product, '--map', mapping]
            reply = cli(case_id + '-target-' + action, [action], source, provider, extra, 2)
            assert reply['diagnostic']['code'] == target['with_provider' if provider is not None else 'without_provider']
    fresh = {r['id']: r for r in data['freshness']}
    assert len(fresh) == len(data['freshness']) == 9 and set(fresh) == set(contract['freshness'])
    for defect in contract['freshness']:
        row = fresh[defect]
        directory = '$RUNS/fresh-' + defect
        source, provider = directory + '/source.vive', directory + '/provider.vive'
        old = cli('fresh-' + defect + '-inspect', ['edit', 'inspect'], source, provider, ['--entry', 'run'])
        before = cli('fresh-' + defect + '-api', ['api'], source, provider, ['--entry', 'run'])
        after = cli('fresh-' + defect + '-after-api', ['api'], source, provider, ['--entry', 'run'])
        assert before == after == row['api_before'] == row['api_after']
        api_identity(before)
        refused = cli('fresh-' + defect + '-stale', ['edit', 'apply'], source, provider,
            ['--entry', 'run', '--expect', old['revision'], '--body-file', directory + '/body.txt'], 2)
        new = cli('fresh-' + defect + '-refresh', ['edit', 'inspect'], source, provider, ['--entry', 'run'])
        applied = cli('fresh-' + defect + '-apply', ['edit', 'apply'], source, provider,
            ['--entry', 'run', '--expect', new['revision'], '--body-file', directory + '/body.txt'])
        assert (old, refused, new, applied) == (row['old'], row['refused'], row['fresh'], row['accepted'])
        assert refused['code'] == contract['stale_edit_diagnostic'] and old['revision'] != new['revision']
        assert (old['provider_revision'] != new['provider_revision']) == (defect.startswith('Core-') or defect == 'foreign-declaring-module')
        assert applied['validation'] == 'surface-check-passed' and applied['core_admission'] == 'not-run'
        assert row['mode'] == contract['file_mode'] and row['temporaries'] == 0
    assert used == set(commands) and wanted == set(cases) and wanted_products == set(products)
    assert {key: data[key] for key in ('accepted_operations', 'refused_operations', 'repair_inspections',
        'core_admissions', 'stale_refusals', 'invalid_body_refusals', 'target_refusals')} == dict(
        accepted_operations=88, refused_operations=75, repair_inspections=15, core_admissions=32,
        stale_refusals=17, invalid_body_refusals=5, target_refusals=7)
