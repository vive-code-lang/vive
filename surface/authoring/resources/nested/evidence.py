"""Validate complete authoring observations against the independent literal oracle."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'scripts'))
from spec_evidence import check_nested_run


def check_core_run(run, cases, freeze):
    expected = [dict(id=c['id'], observed=c['expected']) for c in cases]
    reference = [dict(id=c['id'], observed=dict(inputs=c['inputs'],
        ok=c['expected']['status']=='returned', words=c['expected']['words'], fault=None)) for c in cases]
    assert run['status'] == 'passed' and run['passed'] is True
    assert run['generated_from_surface'] is False and run['freeze_commit'] == freeze
    assert run['case_count'] == len(cases) and run['reference'] == reference
    assert set(run['native']) == {'O0','O2','sanitized'}
    assert all(rows == expected for rows in run['native'].values())
    assert run['grants'] == [dict(id=g,stdout_empty=True) for g in ('ungranted','wrong-grant')]
    assert run['controls'] == [dict(id='read-other-live-owner', admitted=True, detected=True,
        reference=dict(inputs=[0,2],ok=True,words=[0,9,0,0],fault=None),
        native=dict(status='returned',words=[0,9,0,0],events=[
            'open:outer:ok','open:inner:ok','read:inner:ok:9',
            'close:inner:ok:0','close:outer:ok:0'],finalizations=[1,1],live=[False,False]))]


def validate(evidence):
    assert evidence['status'] == 'passed'
    assert set(evidence['runs']) == {'core', 'minimal'}
    cases = json.loads((ROOT / 'surface/tests/resources/nested/cases.json').read_text())['cases']
    refusals = json.loads((ROOT / 'surface/tests/resources/nested/rejections.json').read_text())['cases']
    expected = [dict(id=c['id'], observed=c['expected']) for c in cases]
    reference = [dict(id=c['id'], observed=dict(inputs=c['inputs'],
        ok=c['expected']['status']=='returned', words=c['expected']['words'], fault=None)) for c in cases]
    for treatment, cohort in evidence['runs'].items():
        assert set(cohort) == {'clang','gcc'}
        for run in cohort.values():
            assert run['source_state_start'] == run['source_state_end']
            assert run['source_state_start']['tracked_clean'] is True
            assert run['git_base'] == run['source_state_start']['commit'] == evidence['execution_source']
            assert run['core_tools_built_from'] == evidence['core_tools_built_from']
            if treatment == 'minimal':
                check_nested_run(run, cases, refusals, evidence['minimal_freeze'])
                assert run['source_variant'] == 'authoring-minimized'
                continue
            check_core_run(run, cases, 'ca4136fa')
    assert set(evidence['initial_incomplete_runs']) == {'clang','gcc'}
    for run in evidence['initial_incomplete_runs'].values():
        assert run['status'] == 'failed' and run['passed'] is False
        assert run['reference'] == reference
        assert set(run['native']) == {'O0','O2','sanitized'}
        assert all(rows == expected for rows in run['native'].values())
        assert 'wrong-owner-check' in run['error'] and "unknown library 'storage'" in run['error']
        assert run['controls'] == []


def validate_inferred(evidence):
    assert evidence['status'] == 'passed' and set(evidence['runs']) == {'clang','gcc'}
    cases = json.loads((ROOT / 'surface/tests/resources/nested/cases.json').read_text())['cases']
    refusals = json.loads((ROOT / 'surface/tests/resources/nested/rejections.json').read_text())['cases']
    for run in evidence['runs'].values():
        check_nested_run(run, cases, refusals, evidence['freeze_commit'])
        assert run['source_variant'] == 'authoring-inferred'
        assert run['git_base'] == evidence['execution_source']
        assert run['core_tools_built_from'] == evidence['core_tools_built_from']


def validate_reviewed_core(evidence, variant):
    assert evidence['status'] == 'passed' and set(evidence['runs']) == {'clang','gcc'}
    cases = json.loads((ROOT / 'surface/tests/resources/nested/cases.json').read_text())['cases']
    for run in evidence['runs'].values():
        assert run['source_variant'] == variant
        assert run['source_state_start'] == run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit'] == run['git_base'] == evidence['execution_source']
        assert run['core_tools_built_from'] == evidence['core_tools_built_from']
        check_core_run(run, cases, evidence['freeze_commit'])


def validate_compact(evidence):
    validate_reviewed_core(evidence, 'reviewed-compact-core')


def validate_helper(evidence):
    assert evidence['freeze_commit'] == '0ee5f611f1f66b1d0aeda1d2958694592a43e282'
    validate_reviewed_core(evidence, 'reviewed-helper-core')
