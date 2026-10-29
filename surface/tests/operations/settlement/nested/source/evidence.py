"""Validate actual source edit receipts without invoking the source compiler."""
from copy import deepcopy
import json
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE=Path(__file__).resolve().parent


def validate_edits(record, *, named_results=False, result_row=False, provider_scoped=False, source_module=False, public_source=False):
    assert record['status']=='passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}',record['source_revision'])
    assert record['source_revision']==record['core_tools_built_from']
    assert record['native_execution'] is False and record['public_surface_nesting'] is public_source
    assert sum((named_results,result_row,provider_scoped))<=1
    if public_source:
        assert provider_scoped and not source_module and record['entry_route']=='normal public CLI'
    elif source_module:
        assert provider_scoped and record['entry_route']=='modules.load(experimental_nested=True)'
    else:assert 'entry_route' not in record
    if provider_scoped:assert record['source_form']=='provider-scoped-row'
    elif result_row:assert record['source_form']=='canonical-result-row'
    elif named_results:assert record['source_form']=='named-success-results'
    else:assert 'source_form' not in record
    sources=HERE/'scoped' if provider_scoped else HERE/'row' if result_row else HERE/'named' if named_results else HERE
    corpus=json.loads((sources/'provider-edits.json').read_text())
    receipts=commands(record,'label');wanted=set();queries={};contracts=[];refusals=[]

    def row(label,argv,code=0):
        wanted.add(label);result=receipts[label]
        assert result['argv']==argv and result['exit_code']==code
        if code==0:passed(result)
        else:assert not result['stdout'] and result['stderr']
        return result

    def field(name,ty,entry=True,ok=True,err=True,anchor=None):
        return dict(name=name,ty=ty,entry=entry,ok=ok,err=err,loanFrom=anchor)

    root=field('slot',{'kind':'slice','element':{'kind':'word'}})
    ready=field('ready',{'kind':'nominal','name':'Ready','arguments':[]},ok=False,err=False,anchor='slot')
    stamp=field('stamp',{'kind':'word'},entry=False)
    pair=dict(name='fixture_pair',params=[],keyParams=[],orderParams=[],formals=[root,
        field('first',{'kind':'nominal','name':'Settled','arguments':[]},anchor='slot'),
        field('second',{'kind':'nominal','name':'Settled','arguments':[]},anchor='slot')])
    for engine in corpus['engines']:
        path='$RUNS/'+engine+'/protocol.vive';client='$RUNS/'+engine+'/client.vive'
        for stage in corpus['queries_per_engine']:
            receipt=row(engine+'-'+stage+'-query',['$VIVE_ROOT/surface/vive','core-api',path,
                '--lake','$LAKE','--core-query',engine],3 if stage=='invalid' else 0)
            if stage=='invalid':
                error=json.loads(receipt['stderr'])
                assert error['status']=='tool-error' and 'rejected the program' in error['message']
                continue
            interface=json.loads(receipt['stdout']);queries[(engine,stage)]=interface
            assert not {'fixture_ready','decode_ack'} & {p['name'] for p in interface['procedures']}
            found=[p for p in interface['procedures'] if p['name']=='close_ready'];assert len(found)==1
            expected=[root,deepcopy(ready)]
            if stage in ('added','renamed','masks'):expected.append(stamp)
            if stage in ('renamed','masks'):expected[1]['name']='ticket'
            if stage=='masks':expected[1]['err']=True
            assert found[0]==dict(name='close_ready',params=[],keyParams=[],orderParams=[],formals=expected)
        before=queries[(engine,'before')]
        # All unaffected declarations and nominal authority must remain identical.
        for stage in ('added','renamed','masks','ambiguity'):
            expected=deepcopy(before)
            if stage=='ambiguity':expected['procedures'].append(pair)
            else:
                fields=next(p for p in expected['procedures'] if p['name']=='close_ready')['formals']
                fields.append(stamp)
                if stage in ('renamed','masks'):fields[1]['name']='ticket'
                if stage=='masks':fields[1]['err']=True
            assert queries[(engine,stage)]==expected
        for stage in corpus['checks_per_engine']:
            expected=corpus['ambiguity_contract' if stage=='ambiguity-repaired' else 'generation_contract']
            if public_source and stage!='stale-client':
                key=engine+'-'+stage;directory='$RUNS/'+engine;candidate=directory+'/candidate.vive'
                checked=row(key+'-surface-check',['$VIVE_ROOT/surface/vive','check',candidate,
                    '--core-library',path,'--core-query',engine,'--lake','$LAKE'])
                checked=json.loads(checked['stdout'])
                assert checked['private_unit_profile']=='private-nested-operation-continuation' and checked['core_admission']=='not-run'
                emitted=row(key+'-surface-emit',['$VIVE_ROOT/surface/vive','emit-core-unit',candidate,'--entry','finish',
                    '--core-library',path,'--core-query',engine,'--lake','$LAKE','--output',client,'--map',directory+'/'+stage+'.map.json'])
                assert emitted['stdout']==''
                python=receipts[key+'-surface-context']['argv'][0]
                assert re.fullmatch(r'python(?:\d+(?:\.\d+)*)?',Path(python).name)
                context=row(key+'-surface-context',[python,'$VIVE_ROOT/surface/tools/context.py',candidate,
                    '--entry','finish','--format','structured','--core-library',path,'--lake','$LAKE'])
                context=json.loads(context['stdout']);fields=context['functions']['finish']
                assert fields['admission']=='private-nested-operation-continuation' and not fields.get('experimental',False)
                assert not fields['public'] and context['boundaries']['core_admission']=='not-run'
                assert {edge:[f['name'] for f in fields['roles'] if f[edge]] for edge in ('entry','ok','err')}==expected
            receipt=row(engine+'-'+stage+'-check',['$VIVE_ROOT/core/.lake/build/bin/vive','check',client],
                        1 if stage=='stale-client' else 0)
            if stage=='stale-client':assert "'close_ready' expects 3 arguments" in receipt['stderr']
            else:contracts.append(dict(engine=engine,stage=stage,outer=corpus[
                'ambiguity_contract' if stage=='ambiguity-repaired' else 'generation_contract']))
        for stage,message,line,column in (
            ('added-output','return must retain every live duty and no unavailable role',6,9),
            ('stale-explicit-formal','unknown explicit callee formal',5,7),
            ('changed-exit','both requires identical complete post-call frames',5,21 if provider_scoped else 26),
            ('ambiguous-input','done: omitted input requires exactly one matching live role',3,3)):
            refusals.append(dict(engine=engine,stage=stage,diagnostic=dict(
                code=corpus['source_refusals_per_engine'][stage],message=message,line=line,column=column,source='candidate.vive')))
            if public_source:
                refused=row(engine+'-'+stage+'-surface-refusal',['$VIVE_ROOT/surface/vive','check','$RUNS/'+engine+'/candidate.vive',
                    '--core-library',path,'--core-query',engine,'--lake','$LAKE'],2)
                assert json.loads(refused['stderr'])['diagnostic']==refusals[-1]['diagnostic']
    assert set(receipts)==wanted and record['contracts']==contracts and record['source_rejections']==refusals
    for stage in corpus['queries_per_engine'][:-1]:
        assert queries[('interpreted',stage)]==queries[('compiled',stage)]
