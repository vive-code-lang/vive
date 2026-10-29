"""Literal fresh-query and stale-client evidence for the ambient-duty probe."""
from copy import deepcopy
import json

from surface.tests.operations.retire.evidence import commands, passed


def validate_edits(record):
    assert record['status']=='passed' and not record['working_changes']
    assert record['source_revision']==record['core_tools_built_from']
    assert record['scope']=='internal plan freshness and Core source admission; no public source nesting or native claim'
    assert record['native_execution'] is False and record['public_surface_nesting'] is False
    receipts=commands(record,'label');wanted=set();queries={};refusals=[];contracts=[]
    boundary={'entry':['slot','late','notice'],'ok':['slot','reused'],'err':['slot','late']}

    def row(label,argv,code=0):
        wanted.add(label);result=receipts[label];assert result['argv']==argv and result['exit_code']==code
        if code==0:passed(result)
        else:assert not result['stdout'] and result['stderr']
        return result

    for engine in ('interpreted','compiled'):
        path='$RUNS/'+engine+'/protocol.vive';client='$RUNS/'+engine+'/client.vive'
        for stage in ('before','added','renamed','invalid'):
            receipt=row(engine+'-'+stage+'-query',['$VIVE_ROOT/surface/vive','core-api',path,
                '--lake','$LAKE','--core-query',engine],3 if stage=='invalid' else 0)
            if stage=='invalid':
                error=json.loads(receipt['stderr'])
                assert error['status']=='tool-error' and 'rejected the program' in error['message']
                continue
            interface=json.loads(receipt['stdout']);queries[(engine,stage)]=interface
            assert not {'fixture_ready','decode_ack'} & {p['name'] for p in interface['procedures']}
            found=[p for p in interface['procedures'] if p['name']=='fixture_measure_root'];assert len(found)==1
            proc=found[0]
            assert not any(proc[k] for k in ('params','keyParams','orderParams'))
            names=['slot','size'] if stage=='before' else ['slot','size','stamp'] if stage=='added' else ['view','count','stamp']
            assert proc['formals']==[dict(ty=({'kind':'slice','element':{'kind':'word'}} if i==0 else {'kind':'word'}),
                ok=True,err=True,entry=i==0,name=name,loanFrom=None) for i,name in enumerate(names)]
        # Only the tested provider signature changes; all opaque/issuer metadata
        # remains the actual public query, without inferred construction grants.
        before=queries[(engine,'before')];added=queries[(engine,'added')];renamed=queries[(engine,'renamed')]
        expected=deepcopy(before)
        next(p for p in expected['procedures'] if p['name']=='fixture_measure_root')['formals'].append(
            dict(ty={'kind':'word'},ok=True,err=True,entry=False,name='stamp',loanFrom=None))
        assert expected==added
        expected=deepcopy(added);fields=next(p for p in expected['procedures'] if p['name']=='fixture_measure_root')['formals']
        fields[0]['name']='view';fields[1]['name']='count';assert expected==renamed
        for stage in ('before','stale-client','repaired','renamed'):
            receipt=row(engine+'-'+stage+'-check',['$VIVE_ROOT/core/.lake/build/bin/vive','check',client],1 if stage=='stale-client' else 0)
            if stage=='stale-client':assert "'fixture_measure_root' expects 3 arguments" in receipt['stderr']
        refusals += [dict(label=engine+'-missing-actual',diagnostic='bind every checked callee formal exactly once'),
                     dict(label=engine+'-lost-output',diagnostic='return must retain every live duty and no unavailable role')]
        contracts.append(dict(engine=engine,outer=boundary,new_role=dict(name='stamp',type={'kind':'word'},entry=False,ok=True,err=True)))
    assert set(receipts)==wanted and record['plan_rejections']==refusals and record['contracts']==contracts
    for stage in ('before','added','renamed'):assert queries[('interpreted',stage)]==queries[('compiled',stage)]
