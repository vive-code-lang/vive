"""Validate contextual tags and lexical helpers against frozen literal outputs."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def validate(evidence):
    corpus=json.loads((HERE/'cases.json').read_text());cases=corpus['cases']
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    assert evidence['status']=='passed' and evidence['freeze_commit']=='ae4cbf56'
    assert set(evidence['runs'])=={'clang','gcc'}
    reference,native=[],{}
    for variant in corpus['root_variants']:
        for strategy in ('inline','shared'):
            for entry in dict.fromkeys(c['entry'] for c in cases):
                selected=[c for c in cases if c['entry']==entry]
                label=Path(variant).stem+'-'+strategy+'-'+entry
                reference += [dict(variant=variant,strategy=strategy,id=c['id'],observed=dict(inputs=c['inputs'],
                    ok=c['expected']['status']=='returned',words=c['expected']['words'],fault=None)) for c in selected]
                for profile in ('O0','O2','sanitized'):
                    native[label+'-'+profile]=[dict(id=c['id'],observed=c['expected']) for c in selected]
    for run in evidence['runs'].values():
        assert run['status']=='passed' and run['passed'] is True
        assert run['case_count']==60 and run['freeze_commit']==evidence['freeze_commit']
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit']==run['git_base']==evidence['execution_source']
        assert run['core_tools_built_from']==evidence['core_tools_built_from']
        assert run['reference']==reference and run['native']==native
        assert [r['id'] for r in run['rejections']]==[c['id'] for c in refusals]
        for row,case in zip(run['rejections'],refusals):
            assert row['diagnostic']['code']==case['diagnostic']
            assert row['diagnostic']['source']==case['origin']
        assert run['controls']==[dict(id='wrong-private-helper',admitted=True,detected=True,
            reference=dict(inputs=[2],ok=True,words=[0,2],fault=None),native=dict(status='returned',words=[0,2]))]
        audit=run['sanitizer_execution_stderr_audit']
        assert audit['case_run_files']==240 and audit['nonempty']==[]
