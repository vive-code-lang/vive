"""Join retained Surface evidence to independent cases; never execute a compiler."""
from collections import Counter

STRATEGIES = ('inline', 'shared')
PROFILES = ('O0', 'O2', 'sanitized')
FLOWS = {'early-ok': 0, 'early-err': 1, 'guard-before-open': 2,
         'guard-after-open': 3, 'read-then-guard': 4}
TAGS = {'Ok': 0, 'Operation': 1, 'Cleanup': 2, 'Both': 3, 'Open': 4}


def indexed(records, key, expected_keys):
    rows = {key(record): record for record in records}
    assert len(rows) == len(records), 'duplicate evidence row'
    assert set(rows) == set(expected_keys), 'missing, unexpected or mislabeled evidence row'
    return rows


def check_parameter_run(run, cases):
    assert run['passed'] and run['status'] == 'passed'
    assert run['case_count'] == len(cases)
    counts = Counter(case['entry'] for case in cases)
    expected = {(strategy, entry) for strategy in STRATEGIES for entry in counts}
    rows = indexed(run['runs'], lambda row: (row['strategy'], row['entry']), expected)
    for (strategy, entry), row in rows.items():
        assert row['cases'] == counts[entry], f'{strategy}/{entry}: case count differs from oracle'
        assert row['reference'] == 'passed'
        assert row['native'] == dict.fromkeys(PROFILES, 'passed')
    assert len(run['rejections']) == 9 and len(run['controls']) == 2
    assert all(control['admitted'] and control['detected'] for control in run['controls'])


def owner_reference(case):
    # Encode literal frozen expectations, without simulating resource cleanup.
    expected = case['expected']
    words = []
    if expected['status'] == 'returned':
        variant = expected['variant']
        if variant == 'Both':
            words = [TAGS[variant], expected['primary'], expected['secondary']]
        else:
            words = [TAGS[variant], expected['value'] if variant == 'Ok' else expected['error'], 0]
    return {'inputs': [FLOWS[case['flow']], case['value']],
            'ok': expected['status'] == 'returned', 'words': words, 'fault': None}


def check_owned_run(run, cases):
    assert run['passed'] and run['status'] == 'passed'
    assert run['case_count'] == len(cases)
    expected = {(strategy, case['id']) for strategy in STRATEGIES for case in cases}
    rows = indexed(run['reference'], lambda row: (row['strategy'], row['id']), expected)
    for strategy in STRATEGIES:
        for case in cases:
            assert rows[(strategy, case['id'])]['observed'] == owner_reference(case), 'owner Reference behavior differs'
    assert set(run['native']) == {strategy + '-' + profile for strategy in STRATEGIES for profile in PROFILES}
    for observations in run['native'].values():
        rows = indexed(observations, lambda row: row['id'], [case['id'] for case in cases])
        for case in cases:
            assert rows[case['id']]['observed'] == case['expected'], 'owner native behavior differs'


def check_parameter_evidence(evidence, cases, owner_cases):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    for compiler in ('clang', 'gcc'):
        check_parameter_run(evidence['runs']['parameters-' + compiler], cases)
        check_owned_run(evidence['runs']['parameters-owned-' + compiler], owner_cases)
    if 'post_merge_replay' in evidence:
        runs = evidence['post_merge_replay']['runs']
        check_parameter_run(runs['parameters-current-clang'], cases)
        check_owned_run(runs['parameters-current-owned'], owner_cases)
