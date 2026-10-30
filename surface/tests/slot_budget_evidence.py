"""Validate retained admission/runtime receipts against the frozen source budget."""
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent / 'temporary-words/slot-budget'


def validate(data, *, expectation, lazy=False):
    corpus = json.loads((HERE / 'cases.json').read_text())
    fixed = expectation == 'fixed'
    assert expectation in ('fixed', 'regression')
    assert data['expectation'] == expectation
    assert data['status'] == ('fixed-qualified' if fixed else 'regression-reproduced')
    assert bool(data.get('lazy_locals')) == lazy
    assert data['oracle_freeze'] == '9997d2ba'
    assert data['provider_rejections'] == corpus['provider_rejections']
    assert all(re.fullmatch('[0-9a-f]{40}', data[k])
               for k in ('source_revision', 'core_tools_built_from'))
    rows = {r['label']: r for r in data['commands']}
    emissions = {(r['provider'], r['sites'], r['strategy'], r['mode']): r
                 for r in data['emissions']}
    assert len(rows) == len(data['commands'])
    assert len(emissions) == len(data['emissions']) == 32
    used, reference, native = set(), 0, 0

    def receipt(label, code=0, prefix=None):
        row = rows[label]
        used.add(label)
        assert row['exit_code'] == code
        assert bool(row['stderr']) == bool(code)
        if prefix is not None:
            assert row['argv'][:len(prefix)] == prefix
        return row

    for provider in corpus['providers']:
        stem = Path(provider).stem
        declaration = receipt(stem + '-declarations', prefix=[
            '$VIVE_ROOT/core/.lake/build/bin/declarations',
            '$VIVE_ROOT/surface/tests/temporary-words/slot-budget/' + provider])
        interface = json.loads(declaration['stdout'])
        acquire = next(p for p in interface['procedures'] if p['name'] == 'acquire')
        tag = next(f for f in acquire['formals'] if f['name'] == 'tag')
        assert tag['entry'] and tag['ok']
        assert tag['err'] == (provider == 'provider.vive')
        refusal = corpus['provider_rejections'].get(provider)
        for case in corpus['programs']:
            for strategy in ('inline', 'shared'):
                for mode in ('normal', 'temporary'):
                    count = case['sites']
                    key = (provider, count, strategy, mode)
                    row = emissions[key]
                    admitted = not refusal and (case['normal_admits'] if mode == 'normal' or fixed
                                                else case['regressed_temporary_admits'])
                    assert row['admitted'] == bool(admitted)
                    label = f'{stem}-{count}-{strategy}-{mode}'
                    target = f'$RUNS/{label}/emitted.vive'
                    if mode == 'normal':
                        emitted = receipt(label + '-emit', 0 if admitted else 2,
                                          ['$VIVE_ROOT/surface/vive', 'emit-core-export'])
                        argv = emitted['argv']
                        assert argv[argv.index('--calls') + 1] == strategy
                        assert argv[argv.index('--output') + 1] == target
                        assert argv[argv.index('--core-query') + 1] == 'compiled'
                        if not admitted:
                            assert json.loads(emitted['stderr'])['diagnostic'] == row['diagnostic']
                    if not admitted:
                        expected = refusal or dict(code='S_LIMIT', message='generated slot budget exceeded')
                        assert {k: row['diagnostic'][k] for k in expected} == expected
                        continue
                    assert row['locals'] == (case['normal_locals'] +
                                             (count if mode == 'temporary' and not fixed else 0))
                    receipt(label + '-admit', prefix=[
                        '$VIVE_ROOT/core/.lake/build/bin/vive', 'check', target])
                    for probe in corpus['cases']:
                        ref = receipt(label + '-reference-' + str(probe['input']), prefix=[
                            '$VIVE_ROOT/core/.lake/build/bin/nativeC', 'reference', target,
                            'surface_export', str(probe['input'])])
                        assert json.loads(ref['stdout']) == probe['reference']
                        reference += 1
                    export = receipt(label + '-export', prefix=[
                        '$VIVE_ROOT/core/.lake/build/bin/nativeC', 'export', target,
                        'surface_export', 'vive_outcome'])
                    assert export['stdout_bytes'] > 0
                    for profile in ('O0', 'O2', 'sanitized'):
                        build = receipt(label + '-' + profile + '-build', prefix=['clang-18', '-std=c11'])
                        argv = build['argv']
                        if profile == 'sanitized':
                            assert '-fsanitize=address,undefined' in argv
                            assert '-fno-sanitize-recover=all' in argv
                        else:
                            assert '-' + profile in argv
                        actual = receipt(label + '-' + profile + '-run', prefix=[
                            f'$RUNS/{label}/{profile}', *[str(c['input']) for c in corpus['cases']]])
                        assert [json.loads(line) for line in actual['stdout'].splitlines()] == [
                            c['native'] for c in corpus['cases']]
                        native += len(corpus['cases'])
    assert used == set(rows)
    assert reference == data['reference_observations'] == (60 if fixed else 40)
    assert native == data['native_observations'] == (180 if fixed else 120)
