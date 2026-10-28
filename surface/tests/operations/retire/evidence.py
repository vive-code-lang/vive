"""Reconcile retained private-unit observations with the frozen literal oracles."""
import json
from copy import deepcopy
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def expand_reconciliation(baseline, record):
    """Expand a separate replay whose receipts differ only in Git provenance."""
    assert record['schema_version'] == 1
    assert record['format'] == 'private-duty-baseline-replacements'
    assert record['base_record'] == 'surface-private-duty.json'
    assert record['source_unchanged_from'] == baseline['implementation_revision']
    pin = record['qualification_revision']
    assert re.fullmatch(r'[0-9a-f]{40}', pin)
    assert pin != baseline['implementation_revision']
    paths = {('implementation_revision',)} | {
        ('runs', name, key) for name in ('generated', 'independent_peer')
        for key in ('source_revision', 'core_tools_built_from')}
    replacements = record['replacements']
    assert len(replacements) == len(paths)
    assert {tuple(row['path']) for row in replacements} == paths
    expanded = deepcopy(baseline)
    for row in replacements:
        assert row['value'] == pin
        target = expanded
        for key in row['path'][:-1]:
            target = target[key]
        target[row['path'][-1]] = pin
    validate(expanded)
    return expanded


def commands(run, key):
    rows = run['commands']
    index = {row[key]: row for row in rows}
    assert len(index) == len(rows), 'duplicate command receipt'
    return index


def passed(row):
    assert row['exit_code'] == 0 and not row['stderr'], 'command did not pass cleanly'


def validate_zero_holdout(run):
    """The independent n+0 neighbor must return; n+1 must still trap."""
    assert run['status'] == 'passed' and not run['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}', run['source_revision'])
    assert run['source_revision'] == run['core_tools_built_from']
    assert (run['reference_observations'], run['native_observations']) == (20, 80)
    assert run['source_kind'] == 'generated Surface typed unit'
    corpus = json.loads((HERE/'cases.json').read_text())
    rows = commands(run, 'label')
    expected_rows = {'clang-version', 'gcc-version'}
    for key in expected_rows:
        passed(rows[key])
    groups = set()
    for provider, outcomes in corpus['expected'].items():
        for variant, expected in (('zero-step', outcomes['returned']), ('trapped', outcomes['trapped'])):
            stem = provider+'-'+variant
            for suffix in ('-surface', '-check', '-export'):
                key = stem+suffix; expected_rows.add(key); passed(rows[key])
            assert 'emit-core-unit' in rows[stem+'-surface']['argv']
            candidate = 'candidate-zero.vive' if variant == 'zero-step' else 'candidate-trap.vive'
            assert any(arg.endswith('/'+candidate) for arg in rows[stem+'-surface']['argv'])
            key = stem+'-reference'; groups.add(key); expected_rows.add(key); passed(rows[key])
            wanted = [dict(inputs=[g], ok=expected['ok'], words=expected['words'] if expected['ok'] else [], fault=None)
                      for g in corpus['generations']]
            assert run['observations'][key] == wanted
            assert [json.loads(line) for line in rows[key]['stdout'].splitlines()] == wanted
            for profile in ('clang_O0', 'clang_O2', 'gcc_O2', 'sanitized'):
                key = stem+'-'+profile; groups.add(key)
                assert run['observations'][key] == [dict(generation=g, observed=expected) for g in corpus['generations']]
                cc = key+'-cc'; expected_rows.add(cc); passed(rows[cc])
                if profile == 'sanitized':
                    assert {'-fsanitize=address,undefined', '-fno-sanitize-recover=all'} <= set(rows[cc]['argv'])
                for generation in corpus['generations']:
                    name = key+'-'+str(generation); expected_rows.add(name); passed(rows[name])
                    assert json.loads(rows[name]['stdout']) == expected
    assert set(rows) == expected_rows
    assert set(run['observations']) == groups


def validate(record):
    assert record['status'] == 'passed' and record['profile'] == 'private-view-duty'
    pin = record['implementation_revision']
    assert re.fullmatch(r'[0-9a-f]{40}', pin)
    assert set(record['runs']) == {'generated', 'independent_peer'}
    for run in record['runs'].values():
        assert run['status'] == 'passed' and not run['working_changes']
        assert run['source_revision'] == run['core_tools_built_from'] == pin
    run = record['runs']['generated']
    assert run['source_kind'] == 'generated Surface typed unit'
    assert (run['reference_observations'], run['native_observations']) == (30, 120)
    corpus = json.loads((HERE/'cases.json').read_text())
    receipts = commands(run, 'label')
    for compiler in ('clang', 'gcc'):
        passed(receipts[compiler+'-version'])
    seen = set()
    for provider, outcomes in corpus['expected'].items():
        for variant, expected in {**outcomes, 'checked-values': outcomes['returned']}.items():
            stem = provider+'-'+variant
            for suffix in ('-surface', '-check', '-export'):
                passed(receipts[stem+suffix])
            assert 'emit-core-unit' in receipts[stem+'-surface']['argv']
            reference = [dict(inputs=[g], ok=expected['ok'],
                words=expected['words'] if expected['ok'] else [], fault=None)
                for g in corpus['generations']]
            key = stem+'-reference'; seen.add(key)
            assert run['observations'][key] == reference, 'reference outcome changed'
            passed(receipts[key])
            assert [json.loads(line) for line in receipts[key]['stdout'].splitlines()] == reference
            for profile in ('clang_O0', 'clang_O2', 'gcc_O2', 'sanitized'):
                key = stem+'-'+profile; seen.add(key)
                assert run['observations'][key] == [dict(generation=g, observed=expected)
                                                   for g in corpus['generations']], 'native outcome changed'
                passed(receipts[key+'-cc'])
                if profile == 'sanitized':
                    assert '-fsanitize=address,undefined' in receipts[key+'-cc']['argv']
                    assert '-fno-sanitize-recover=all' in receipts[key+'-cc']['argv']
                for generation in corpus['generations']:
                    row = receipts[key+'-'+str(generation)]; passed(row)
                    assert json.loads(row['stdout']) == expected, 'native command contradicts observation'
    assert set(run['observations']) == seen, 'missing or unexpected observation group'
    rejections = json.loads((HERE/'rejections.json').read_text())['cases']
    assert run['source_rejections'] == [case['id'] for case in rejections]
    for case in rejections:
        row = receipts[case['id']]
        assert row['exit_code'] == 2
        assert json.loads(row['stderr'])['diagnostic']['code'] == case['diagnostic']
    boundaries = {'private-issuer': "'fixture_ready' is private to its module",
        'private-client': "'surface_retire' is private to its module",
        'different-empty-view': 'belongs to a different view',
        'raw-trampoline-host': 'value entry needs'}
    assert set(run['generated_boundary_rejections']) == set(boundaries)
    for name, reason in boundaries.items():
        assert receipts[name]['exit_code'] == 1 and reason in receipts[name]['stderr']
    passed(receipts['same-empty-view-control'])
    peer = record['runs']['independent_peer']
    assert peer['client'] == 'generated Surface plus explicit Result observer adapter'
    assert (peer['reference_observations'], peer['native_observations']) == (6, 24)
    receipts = commands(peer, 'name')
    for policy in ('stock', 'refusal'):
        for suffix in ('-surface', '-check', '-export'):
            passed(receipts[policy+suffix])
        for generation in (0, 7, 2**64-1):
            row = receipts[policy+'-reference-'+str(generation)]; passed(row)
            assert json.loads(row['stdout']) == ({'status': 'ok', 'result': 73}
                if policy == 'stock' else {'status': 'err', 'result': None})
    for compiler in ('gcc', 'clang'):
        for suffix in ('-stock', '-refusal', '-link', '-physical'):
            passed(receipts[compiler+suffix])
        assert receipts[compiler+'-physical']['stdout'].strip() == '12 native calls, including six actual allocator refusals'
    for policy in ('stock', 'refusal'):
        assert '-fsanitize=address,undefined' in receipts['clang-'+policy]['argv']
        assert '-fno-sanitize-recover=all' in receipts['clang-'+policy]['argv']
    boundaries = {'private-sink': 'private to its module', 'private-issuer': 'private to its module',
                  'dropped-duty': 'must be vacant', 'raw-trampoline-export': 'value entry needs'}
    assert set(peer['rejected_boundaries']) == set(boundaries)
    for name, reason in boundaries.items():
        assert receipts[name]['exit_code'] == 1 and reason in receipts[name]['stderr']
