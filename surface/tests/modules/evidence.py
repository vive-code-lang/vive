"""Match retained observations to the frozen literal module corpus."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def validate(evidence, *, edited=False):
    corpus = json.loads((HERE/('edited-cases.json' if edited else 'cases.json')).read_text())
    cases = corpus['cases']
    refusals = json.loads((HERE/'rejections.json').read_text())['cases']
    assert evidence['status'] == 'passed'
    assert evidence['freeze_commit'] == ('b9557713' if edited else 'b5cb22cf')
    assert set(evidence['runs']) == {'clang', 'gcc'}
    entries = list(dict.fromkeys(c['entry'] for c in cases))
    reference, native = [], {}
    for strategy in ('inline', 'shared'):
        for entry in entries:
            selected = [c for c in cases if c['entry'] == entry]
            reference += [dict(strategy=strategy, id=c['id'], observed=dict(inputs=c['inputs'],
                ok=c['expected']['status']=='returned', words=c['expected']['words'], fault=None)) for c in selected]
            for profile in ('O0', 'O2', 'sanitized'):
                native[f'{strategy}-{entry}-{profile}'] = [dict(id=c['id'], observed=c['expected']) for c in selected]
    # Locations are determined from the refused source ownership, not output labels.
    origins = {'closed-public-signature':'units.vive', 'private-type-in-export':'units.vive',
               'unused-invalid-helper':'units.vive', 'cycle':'b.vive'}
    for run in evidence['runs'].values():
        assert run['status'] == 'passed' and run['passed'] is True
        assert run['freeze_commit'] == evidence['freeze_commit'] and run['case_count'] == len(cases)
        assert run['source_state_start'] == run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit'] == run['git_base'] == evidence['execution_source']
        assert run['core_tools_built_from'] == evidence['core_tools_built_from']
        assert run['reference'] == reference and run['native'] == native
        assert [r['id'] for r in run['rejections']] == [c['id'] for c in refusals]
        for observed, case in zip(run['rejections'], refusals):
            diagnostic = observed['diagnostic']
            assert diagnostic['code'] == case['diagnostic']
            assert diagnostic['source'] == origins.get(case['id'], 'entry.vive')
            assert diagnostic['line'] > 0 and diagnostic['column'] > 0
        assert run['controls'] == [dict(id='private-dependency-body', admitted=True, detected=True,
            public_contract_unchanged=True, reference=dict(inputs=[0],ok=True,words=[0,2],fault=None),
            native=dict(status='returned',words=[0,2]))]
        if edited:
            edit = run['edit'];before, applied, after = edit['before'], edit['applied'], edit['after']
            assert edit['dependencies_unchanged'] is True
            assert before['body'] == '{ return u.bump(n); }' and after['body'] == corpus['replacement']
            assert applied['status'] == 'applied' and applied['durability'] == 'fsync-completed'
            assert before['revision'] != applied['revision'] == after['revision']
            for response in (before, applied, after):
                assert response['revision_scope'] == 'complete-module-source-graph'
                assert response['validation'] == 'surface-check-passed' and response['core_admission'] == 'not-run'
            assert run['stale_edit']['root_unchanged'] is True
            assert run['stale_edit']['rejected']['code'] == corpus['dependency_edit']['stale_edit']
            assert run['stale_edit']['rejected']['status'] == 'rejected'
