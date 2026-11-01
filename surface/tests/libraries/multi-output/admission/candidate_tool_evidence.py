"""Validate finite candidate tool/freshness receipts, not native correctness."""
from importlib import import_module
import json
import re

sources = import_module('surface.tests.libraries.multi-output.admission.candidate_sources')


def validate(data):
    assert data['status'] == 'passed' and data['route'] == 'normal-word-tools-freshness-v1'
    assert data['source_dirty'] is False and data['normal_loader_candidate'] is True
    assert data['qualified_release'] is False
    assert data['base_contract_freeze'] == 'fb5e040c' and data['source_profile_freeze'] == '704f8194'
    assert data['source_comment_profile_freeze'] == '1096fa7b'
    assert data['source_diagnostic_profile'] == 'existing-outcome-shape-diagnostic-v1'
    for name in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[name])
    corpus = sources.read()
    commands = {r['label']: r for r in data['commands']}
    assert len(commands) == len(data['commands']) == 180
    cases = {(r['order'], r['id']): r for r in data['cases']}
    assert len(cases) == len(data['cases']) == 44
    wanted = set()
    labels = {'python-version', 'lean-version'}

    def reply(label, code=0):
        labels.add(label)
        row = commands[label]
        assert row['exit_code'] == code and 'outcome' not in row
        assert row['cwd'] == '$VIVE_ROOT'
        assert not (row['stdout'] if code else row['stderr'])
        return json.loads(row['stdout'] if code == 0 else row['stderr'])

    assert commands['python-version']['argv'] == ['$VIVE_ROOT/.venv/bin/python', '--version']
    assert commands['lean-version']['argv'] == ['$LAKE', 'env', 'lean', '--version']
    assert commands['lean-version']['cwd'] == '$VIVE_ROOT/core'
    for version in ('python-version', 'lean-version'):
        assert commands[version]['exit_code'] == 0 and not commands[version]['stderr']
    for order, source in corpus['sources'].items():
        wanted.add((order, 'public-tools'))
        baseline = cases[order, 'public-tools']
        assert baseline['status'] == 'passed' and baseline['source'] == source
        for suffix in ('provider-check', 'provider-query'):
            labels.add(order + '-' + suffix)
            assert commands[order + '-' + suffix]['exit_code'] == 0 and not commands[order + '-' + suffix]['stderr']
        assert json.loads(commands[order + '-provider-query']['stdout']) == baseline['provider_interface']
        checked = reply(order + '-check')
        assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
        assert reply(order + '-api') == baseline['api']
        projected = reply(order + '-core-api')
        assert projected['procedures'] == [p for p in baseline['provider_interface']['procedures'] if p['name'] == 'deliver']
        for mode, record in zip(('structured', 'source', 'auto'), baseline['contexts']):
            assert record['format'] == mode and record['reply'] == reply(order + '-context-' + mode)
            assert record['reply']['validation'] == 'surface-check-passed'
        assert baseline['inspection'] == reply(order + '-inspect')
        assert baseline['inspection']['validation'] == 'surface-check-passed'
        for calls in ('inline', 'shared'):
            for suffix in ('emit', 'Core-check'):
                label = order + '-' + calls + '-' + suffix
                labels.add(label)
                assert commands[label]['exit_code'] == 0 and not commands[label]['stderr']
            assert commands[order + '-' + calls + '-emit']['stdout'] == ''
        for case in corpus['cases']:
            if case['kind'] in ('native-export', 'legacy'):
                continue
            name, kind = case['id'], case['kind']
            wanted.add((order, name))
            record = cases[order, name]
            prefix = order + '-' + name
            assert record['status'] == 'passed' and record['kind'] == kind
            assert record['source_before'] == source and record['source_mode_before'] == record['source_mode_after'] == 0o640
            before = reply(prefix + '-inspect')
            assert record['before'] == before and before['validation'] == 'surface-check-passed'
            assert before['core_admission'] == 'not-run'
            expected_source = source
            if kind in ('apply', 'retry'):
                applied = reply(prefix + '-apply')
                assert record['applied'] == applied and applied['status'] == 'applied'
                assert applied['validation'] == 'surface-check-passed' and applied['core_admission'] == 'not-run'
                expected_source = source.replace('{ return deliver(n); }', '{ return Ok(n,7); }', 1)
                after = reply(prefix + '-inspect-applied')
                assert applied['revision'] == after['revision'] != before['revision']
            if kind in ('replace', 'append-restore-mtime'):
                mutation, = record['mutations']
                assert mutation['path'] == case['path']
                original = source if case['path'] == 'source.vive' else corpus['files'][case['path']]
                changed = (original.replace(case['before'], case['after'], 1) if kind == 'replace' else original + case['text'])
                assert mutation['before'] == original and mutation['after'] == changed
                if kind == 'append-restore-mtime':
                    assert mutation['mtime_restored'] is True
                if case['path'] == 'source.vive':
                    expected_source = changed
            if kind == 'equal-byte-symlink-retarget':
                mutation, = record['mutations']
                assert mutation['equal_bytes'] is True and mutation['old_target_intact'] is True
                assert mutation['old_target'] != mutation['new_target']
                assert mutation['text'] == corpus['files'][case['path']]
            if kind == 'rename-input':
                labels.add(prefix + '-valid-changed-Core')
                assert commands[prefix + '-valid-changed-Core']['exit_code'] == 0
                mutation, = record['mutations']
                assert mutation['before'] == corpus['files']['provider.vive']
                assert mutation['after'] == re.sub(r'\bn\b', 'other', mutation['before'])
            assert record['source_after'] == expected_source
            if kind == 'apply':
                assert record['after'] == after
                continue
            refusal = reply(prefix + '-refuse', 2)
            assert record['refusal'] == refusal and refusal['status'] == 'rejected'
            code = refusal.get('code', refusal.get('diagnostic', {}).get('code'))
            assert code == case.get('old_edit', case.get('expected'))
            directory = '$RUNS/' + order + '/' + name
            assert record['absent_products'] == [directory + '/emitted.vive', directory + '/emitted.map.json']
            if kind == 'rename-input':
                assert record['fresh_check'] == reply(prefix + '-fresh-check', 2)
                assert record['fresh_check']['diagnostic']['code'] == 'S_LIBRARY'
            elif code == 'E_STALE':
                after = reply(prefix + '-fresh-inspect')
                api = reply(prefix + '-fresh-api')
                assert record['after'] == after and record['after_api'] == api and record['before_api'] == baseline['api']
                assert api['fingerprint'] == baseline['api']['fingerprint']
                if kind == 'wrong-revision':
                    assert after['revision'] == before['revision']
                    argv = commands[prefix + '-refuse']['argv']
                    supplied = argv[argv.index('--expect') + 1]
                    assert supplied != after['revision']
                    if case['revision'] == 'source-blob':
                        label = prefix + '-source-blob'
                        labels.add(label)
                        assert commands[label]['argv'] == ['git', 'hash-object', '--no-filters', '--stdin']
                        assert commands[label]['stdin'] == source and commands[label]['exit_code'] == 0
                        assert supplied == commands[label]['stdout'].strip()
                    else:
                        assert supplied == baseline['api']['fingerprint']
                else:
                    assert after['revision'] != before['revision']
    assert wanted == set(cases) and labels == set(commands)
    assert len(data['artifacts']) == data['emitted_admissions'] == 4
    for artifact in data['artifacts']:
        assert artifact['source'] == corpus['sources'][artifact['order']]
        assert artifact['provider'] == corpus['files']['provider.vive']
        assert artifact['dependencies'] == corpus['files']
        assert artifact['emission_reply'] == '' and artifact['mappings'] and 'call deliver ' in artifact['core']
        assert artifact['api'] == cases[artifact['order'], 'public-tools']['api']
        assert artifact['mappings']['source'] == 'source.vive' and artifact['mappings']['mappings']
        for mapping in artifact['mappings']['mappings']:
            assert 1 <= mapping['core_line'] <= len(artifact['core'].splitlines())
    assert data['public_tool_orders'] == 2 and data['freshness_cases'] == 42
