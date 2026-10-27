"""Check full named-module observations against the independent freezes."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def validate(evidence,initial=False):
    corpus=json.loads((HERE/'cases.json').read_text());cases=corpus['cases']
    if not initial:cases=cases+json.loads((HERE/'binding-holdouts.json').read_text())['cases']
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    assert evidence['status']=='passed' and evidence['freeze_commit']=='7e28e146'
    assert set(evidence['runs'])=={'clang','gcc'}
    if not initial:assert evidence['holdout_freeze_commit']=='53c5372d'
    reference,native=[],{}
    for variant in corpus['root_variants']:
        for strategy in ('inline','shared'):
            for entry in dict.fromkeys(c['entry'] for c in cases):
                selected=[c for c in cases if c['entry']==entry]
                label=Path(variant).stem+'-'+strategy+'-'+entry
                rows=[dict(id=c['id'],observed=dict(inputs=c['inputs'],ok=c['expected']['status']=='returned',words=c['expected']['words'],fault=None)) for c in selected]
                reference.extend(dict(variant=variant,strategy=strategy,**row) for row in rows)
                for profile in ('O0','O2','sanitized'):native[label+'-'+profile]=rows
    for run in evidence['runs'].values():
        assert run['status']=='passed' and run['passed'] is True
        assert run['freeze_commit']==evidence['freeze_commit'] and run['case_count']==len(cases)
        if not initial:assert run['holdout_freeze_commit']==evidence['holdout_freeze_commit']
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit']==run['git_base']==evidence['execution_source']
        assert run['core_tools_built_from']==evidence['core_tools_built_from']
        assert run['reference']==reference and run['native']==native
        assert [r['id'] for r in run['rejections']]==[c['id'] for c in refusals]
        for row,case in zip(run['rejections'],refusals):
            assert row['diagnostic']['code']==case['diagnostic'] and row['diagnostic']['source']==case['origin']
        wrong=dict(inputs=[2],ok=True,words=[2,1,0],fault=None)
        assert run['controls']==[dict(id='swapped-error-payloads',admitted=True,detected=True,reference=wrong,native=wrong)]
        audit=run['sanitizer_execution_stderr_audit']
        assert audit['case_run_files']==len(cases)*4 and audit['nonempty']==[]
