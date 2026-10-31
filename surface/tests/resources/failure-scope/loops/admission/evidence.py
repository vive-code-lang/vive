"""The old public boundary includes non-admitting editor recovery responses."""
from importlib import import_module
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
closed=import_module('surface.tests.resources.failure-scope.loops.admission.closed')
controls=import_module('surface.tests.resources.failure-scope.loops.controls')
PREFIX='$VIVE_ROOT/surface/tests/resources/failure-scope/loops/admission/'
PROVIDER='$VIVE_ROOT/surface/tests/resources/loops/provider.vive'


def validate_closed(data):
    assert data['route']=='normal-loop-prechange-closed-v1' and data['status']=='passed' and data['source_dirty'] is False
    assert data['normal_admission'] is False and data['output_publications']==0 and data['proposal']=='fcf17d09'
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    manifest=json.loads((HERE/'cases.json').read_text());commands={r['label']:r for r in data['commands']}
    assert len(commands)==len(data['commands'])==96
    sources=[];wanted=[];inspections=0;refusals=0
    common=['--core-library',PROVIDER,'--core-query','compiled','--lake','$LAKE']
    def command(label,argv,inspection=False):
        nonlocal inspections,refusals
        wanted.append(label);row=commands[label];assert row['argv']==argv and 'Traceback' not in row['stderr'] and 'outcome' not in row
        if inspection:
            assert row['exit_code']==0 and not row['stderr'];reply=json.loads(row['stdout'])
            assert reply['validation']=='surface-check-failed' and reply['diagnostic']['code']=='S_SCOPE'
            assert reply['core_admission']=='not-run' and reply['revision_scope']=='surface-source-graph-and-core-provider-closure'
            assert reply['body'] and reply['revision'] and reply['provider_revision'];inspections+=1
        else:
            assert row['exit_code']==2 and not row['stdout'] and json.loads(row['stderr'])['diagnostic']['code']=='S_SCOPE';refusals+=1
    for family in manifest['positive_families']:
        for policy in family['policies']:
            key=family['id']+'-'+policy;directory='$RUNS/'+key;source=directory+'/input.vive'
            sources.append(dict(id=key,source=controls.scope_source(policy,family['suite']),files={},kind='future-positive'))
            for entry in family['entries']:
                label=key+'-'+entry
                for action,argv in [('check',['$VIVE_ROOT/surface/vive','check',source]),
                    ('api',['$VIVE_ROOT/surface/vive','api',source,'--entry',entry]),
                    ('context',['$VIVE_ROOT/.venv/bin/python','$VIVE_ROOT/surface/tools/context.py',source,'--entry',entry]),
                    ('inspect',['$VIVE_ROOT/surface/vive','edit','inspect',source,'--entry',entry])]:
                    command(label+'-'+action,[*argv,*common],inspection=action=='inspect')
                for calls in ('inline','shared'):
                    command(label+'-'+calls,['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry',entry,'--calls',calls,
                        '--output',directory+'/'+entry+'-'+calls+'.vive','--map',directory+'/'+entry+'-'+calls+'.map.json',*common])
    for case in manifest['refusals']:
        key=case['id'];directory='$RUNS/'+key;source=directory+'/input.vive';text,extra=closed.negative(key)
        sources.append(dict(id=key,source=text,files=extra,kind='future-refusal',future_code=case['code']))
        command(key+'-check',['$VIVE_ROOT/surface/vive','check',source,*common])
        for calls in ('inline','shared'):
            command(key+'-'+calls,['$VIVE_ROOT/surface/vive','emit-core-export',source,'--entry','run','--calls',calls,
                '--output',directory+'/'+calls+'.vive','--map',directory+'/'+calls+'.map.json',*common])
    assert list(commands)==wanted and data['sources']==sources and len(sources)==20
    assert data['refusals']==refusals==86 and data['recoverable_inspections']==inspections==10
