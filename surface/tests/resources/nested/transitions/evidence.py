"""Exact checks against the independent transition histories, without compilation."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def validate(evidence):
    assert evidence['status'] == 'passed'
    assert set(evidence['runs']) == {'original', 'reversed'}
    cases = json.loads((HERE / 'cases.json').read_text())['cases']
    refusals = json.loads((HERE.parent / 'rejections.json').read_text())['cases']
    denied = [r['id'] for r in refusals] + ['transition-outer-before-new', 'transition-outer-before-retained']
    for order, cohort in evidence['runs'].items():
        assert set(cohort) == {'clang', 'gcc'}
        for run in cohort.values():
            assert run['status'] == 'passed' and run['passed'] is True
            assert run['case_count'] == len(cases) == 14
            assert run['freeze_commit'] == '0a2140c'
            assert run['source_variant'] == 'nested-transitions' and run['arm_order'] == order
            assert run['require_clean_source'] is True
            assert run['source_state_start'] == run['source_state_end']
            assert run['source_state_start']['tracked_clean'] is True
            assert run['git_base'] == run['source_state_start']['commit'] == evidence['surface_source']
            assert run['core_tools_built_from'] == evidence['core_tools_built_from']
            expected = []
            for strategy in ('inline', 'shared'):
                for case in cases:
                    e = case['expected']
                    expected.append(dict(strategy=strategy, id=case['id'], observed=dict(
                        inputs=case['inputs'], ok=e['status']=='returned', words=e['words'], fault=None)))
            assert run['reference'] == expected
            assert set(run['native']) == {s+'-'+p for s in ('inline','shared')
                                         for p in ('O0','O2','sanitized')}
            expected = [dict(id=c['id'], observed=c['expected']) for c in cases]
            assert all(rows == expected for rows in run['native'].values())
            assert [r['id'] for r in run['rejections']] == denied
            assert all(r['diagnostic']['code'] == 'S_RESOURCE' for r in run['rejections'])
            assert all('innermost' in r['diagnostic']['message'] for r in run['rejections'][-2:])
            assert run['grants'] == [dict(id=s+g, stdout_empty=True)
                for s in ('inline','shared') for g in ('-ungranted','-wrong-grant')]
            assert len(run['controls']) == 1
            control = run['controls'][0]
            assert control['id'] == 'force-transition-success'
            assert control['admitted'] is True and control['detected'] is True
            assert control['reference'] == dict(inputs=[1,2],ok=True,words=[0,5,0,0],fault=None)
            assert control['native'] == dict(status='returned',words=[0,5,0,0],
                events=['open:outer:ok','open:inner:ok','read:outer:ok:5',
                        'close:inner:ok:0','close:outer:ok:0'], finalizations=[1,1],live=[False,False])
