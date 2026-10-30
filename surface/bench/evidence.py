"""Validate the full-command timing inventory and recompute every headline."""
import random
import re
import statistics


def validate(data):
    assert data['status'] == 'passed' and data['rounds'] >= 7
    assert data['ordering_seed'] == 7319 and data['cpu'] >= 0
    assert all(re.fullmatch('[0-9a-f]{40}', data[k]) for k in ('source_revision', 'core_tools_built_from'))
    keys = [f'{fixture}-{engine}-{phase}' for fixture in ('words', 'owners')
            for engine in ('interpreted', 'compiled') for phase in ('query', 'emit', 'pipeline')]
    assert list(data['treatments']) == keys and set(data['summary']) == set(keys)
    assert set(data['fixtures']) == set(data['matched_outputs']) == {'words', 'owners'}
    assert set(data['tools']) == {'lake', 'clang'}
    assert len(data['preflight']) == 12
    assert [r['id'] for r in data['preflight']] == keys
    assert len(data['samples']) == data['rounds'] * 12
    rng = random.Random(7319)
    expected_order = []
    for i in range(data['rounds']):
        ordered = list(keys); rng.shuffle(ordered)
        expected_order.extend((key, i) for key in ordered)
    assert [(r['id'], r['round']) for r in data['samples']] == expected_order
    for key in keys:
        fixture, engine, phase = key.split('-'); commands = data['treatments'][key]
        assert len(commands) == (4 if phase == 'pipeline' else 1)
        front = commands[0]
        assert front[:2] == ['$VIVE_ROOT/surface/vive', 'core-api' if phase == 'query' else 'emit-core-export']
        assert front[front.index('--core-query') + 1] == engine
        assert front[front.index('--lake') + 1] == '$LAKE'
        spec = data['fixtures'][fixture]
        assert front[2] == '$VIVE_ROOT/' + spec['provider' if phase == 'query' else 'source']
        if phase != 'query':
            assert front[front.index('--core-library') + 1] == '$VIVE_ROOT/' + spec['provider']
            assert front[front.index('--entry') + 1] == spec['entry']
            assert front[front.index('--map') + 1] == f'$RUNS/{fixture}-{engine}/emitted.map.json'
        if phase == 'pipeline':
            assert commands[1][:2] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check']
            assert commands[2][:2] == ['$VIVE_ROOT/core/.lake/build/bin/nativeC', 'export']
            assert commands[3][:3] == ['clang-18', '-std=c11', '-O2'] and '-c' in commands[3]
        rows = [r for r in data['samples'] if r['id'] == key]
        assert len(rows) == data['rounds']
        for row in [*rows, *[r for r in data['preflight'] if r['id'] == key]]:
            assert row['round'] >= -1 and row['elapsed_ns'] > 0 and row['child_cpu_seconds'] > 0
            stages = row['stages']
            assert [s['stage'] for s in stages] == list(range(len(commands)))
            assert all(s['exit_code'] == 0 and s['elapsed_ns'] > 0 and s['peak_rss_kib'] > 0 for s in stages)
            assert sum(s['elapsed_ns'] for s in stages) <= row['elapsed_ns']
            assert row['max_stage_rss_kib'] == max(s['peak_rss_kib'] for s in stages)
        assert data['summary'][key] == {field:statistics.median(r[field] for r in rows)
            for field in ('elapsed_ns', 'child_cpu_seconds', 'max_stage_rss_kib')}
    for sizes in data['matched_outputs'].values():
        assert set(sizes) == {'emitted.vive', 'emitted.map.json', 'generated.c', 'object_bytes'}
        assert all(sizes[k] > 0 for k in ('emitted.vive', 'emitted.map.json', 'generated.c'))
        assert len(sizes['object_bytes']) == 2 and all(v > 0 for v in sizes['object_bytes'])
