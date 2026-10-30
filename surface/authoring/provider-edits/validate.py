"""Recompute cost claims and enforce complete retained study accounting."""
import json
import random
import re
import statistics
import sys


def validate(data):
    import tiktoken
    assert data['status'] == 'passed' and data['rounds'] == 11
    assert data['ordering_seed'] == 48107 and data['cpu'] >= 0
    assert data['tokenizer'] == 'tiktoken '+tiktoken.__version__ == 'tiktoken 0.12.0'
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])
    compare = data.get('compare_rechecks', False)
    engines = data.get('compare_engines', False)
    assert not (compare and engines)
    variants = ('interpreted', 'compiled') if engines else ('checked', 'sources')
    keys = [f'{name}-{mode}' for name in ('ticket', 'file') for mode in variants] \
        if compare or engines else ['ticket', 'file']
    assert list(data['commands']) == keys
    assert set(data['payloads']) == set(data['summary']) == set(data['output_sizes']) == set(keys)
    assert [r['id'] for r in data['preflight']] == keys
    rng = random.Random(48107); expected = []
    for i in range(11):
        order = list(keys); rng.shuffle(order); expected.extend((key, i) for key in order)
    assert [(r['id'], r['round']) for r in data['samples']] == expected
    for key in keys:
        assert len(data['commands'][key]) == 5
        assert all(v > 0 for v in data['output_sizes'][key].values())
        rows = [r for r in data['samples'] if r['id'] == key]
        for row in [*rows, *[r for r in data['preflight'] if r['id'] == key]]:
            stages = row['stages']; phases = row['editor_phases']
            assert [s['stage'] for s in stages] == ['editor', 'export', 'admission', 'c', 'object']
            assert all(s['exit_code'] == 0 and s['elapsed_ns'] > 0 and not s['stderr'] for s in stages)
            assert row['elapsed_ns'] >= sum(s['elapsed_ns'] for s in stages)
            assert row['child_cpu_seconds'] == sum(s['child_cpu_seconds'] for s in stages)
            assert row['max_stage_rss_kib'] == max(s['peak_rss_kib'] for s in stages) > 0
            captures = phases['captures']; assert len(captures) == 4
            assert all(c['wall_ns'] > 0 and c['cpu_seconds'] > 0 for c in captures)
            assert phases['editor_wall_ns'] == phases['other_editor_wall_ns']+sum(c['wall_ns'] for c in captures)
            assert phases['other_editor_wall_ns'] > 0
            if compare or engines:
                mode = 'checked' if engines else key.rsplit('-', 1)[1]
                assert [c['kind'] for c in captures] == ['checked', mode, 'checked', mode]
                if engines:
                    engine = key.rsplit('-', 1)[1]
                    assert all(c['engine'] == engine for c in captures)
        summary = {k:statistics.median(r[k] for r in rows) for k in
                   ('elapsed_ns', 'child_cpu_seconds', 'max_stage_rss_kib')}
        summary['stage_medians_ns'] = {s:statistics.median(
            next(t['elapsed_ns'] for t in r['stages'] if t['stage'] == s) for r in rows)
            for s in ('editor', 'export', 'admission', 'c', 'object')}
        summary['capture_median_ns'] = statistics.median(
            sum(c['wall_ns'] for c in r['editor_phases']['captures']) for r in rows)
        assert summary == data['summary'][key]
        payload = data['payloads'][key]
        assert len(payload['parts']['requests']) == len(payload['parts']['replies']) == 2
        for reply in payload['parts']['replies']:
            body = json.loads(reply)
            assert body['core_admission'] == 'not-run'
            assert body['boundaries']['unbound'] == 'compiler, foreign implementations, tests and intent'
            assert re.fullmatch('[0-9a-f]{40}', body['revision'])
        for codec in ('cl100k_base', 'o200k_base'):
            enc = tiktoken.get_encoding(codec)
            counts = {k:sum(len(enc.encode(s, disallowed_special=())) for s in strings)
                      for k, strings in payload['parts'].items()}
            counts['exchange_subtotal'] = counts['requests']+counts['replies']
            counts['source_subtotal'] = counts['surface_source']+counts['provider_source']+counts['foreign_test_adapter']
            counts['total_disclosed'] = counts['exchange_subtotal']+counts['source_subtotal']
            assert counts == payload['counts'][codec]
        assert payload['bytes'] == {k:sum(len(s.encode()) for s in strings) for k,strings in payload['parts'].items()}
    if compare or engines:
        marker = 'query_engine' if engines else 'recheck'
        assert data[marker+'_public_replies_and_context_equal'] is True
        for name in ('ticket', 'file'):
            sides = [data['payloads'][name+'-'+m]['parts'] for m in variants]
            assert data['output_sizes'][name+'-'+variants[0]] == data['output_sizes'][name+'-'+variants[1]]
            for field in ('replies', 'surface_source', 'provider_source', 'foreign_test_adapter'):
                assert sides[0][field] == sides[1][field]


if __name__ == '__main__':
    for path in sys.argv[1:]:
        with open(path) as stream: validate(json.load(stream))
        print('PASS:', path)
