"""Validate independent settlement observations and actual command receipts."""
import json
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE=Path(__file__).resolve().parent


def validate(record, *, generation=False, planned=False, ambient=False, ambient_refusal=False, declared_results=False, source=None, named_results=False, result_row=False, provider_scoped=False, source_module=False, public_source=False):
    assert __debug__, 'qualification requires assertions'
    assert record['status']=='passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}',record['source_revision'])
    assert record['source_revision']==record['core_tools_built_from']
    assert not (generation and ambient)
    assert not ambient_refusal or ambient
    assert not (named_results or result_row or provider_scoped) or source
    assert sum((named_results,result_row,provider_scoped))<=1
    if public_source:
        assert provider_scoped and source and not source_module
        assert record['entry_route']=='normal public CLI'
    elif source_module:
        assert provider_scoped and source
        assert record['entry_route']=='modules.load(experimental_nested=True)'
    else:assert 'entry_route' not in record
    expected_kind=(('internal nested-call ambient-duty plan' if planned else
        'hand-Core ambient-duty settlement') if ambient else ('internal nested-call generation plan' if generation else
        'internal nested-call settlement plan') if planned else 'instrumented hand-Core generation holdout' if generation
                                  else 'hand-Core settlement; no Surface nested-call admission')
    if declared_results:
        assert generation and planned and not ambient
        expected_kind='internal declared-word generation plan'
    if source:
        assert source in ('inferred','explicit','generation','ambient') and planned and not declared_results
        assert generation==(source=='generation') and ambient==(source=='ambient')
        expected_kind=('experimental named-result source: ' if named_results else 'experimental nested source: ')+source
        if result_row: expected_kind='experimental canonical-result row: '+source
        if provider_scoped: expected_kind='experimental provider-scoped row: '+source
        if source_module: expected_kind='experimental module provider-scoped row: '+source
        if public_source: expected_kind='public module provider-scoped row: '+source
    assert record['source_kind']==expected_kind+(' (forced helper refusal)' if ambient_refusal else '')
    fixtures=HERE/'generation' if generation else HERE
    corpus=json.loads((fixtures/'cases.json').read_text())
    cases=corpus['cases']; mutations=corpus['admitted_policy_mutants']
    receipts=commands(record,'label'); wanted=set(); observed_keys=set()

    def receipt(label,argv):
        wanted.add(label); row=receipts[label]; passed(row); assert row['argv']==argv
        return row

    cc=receipts['clang-version']['argv'][0]
    assert 'clang version' in receipt('clang-version',[cc,'--version'])['stdout'].lower()
    core='$VIVE_ROOT/core'; scope='$VIVE_ROOT/surface/tests/operations/settlement'+('/generation' if generation else '')
    profiles={'clang_O0':['-O0'],'clang_O2':['-O2'],
        'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
    for variant in ('baseline',*mutations):
        directory='$RUNS/'+variant; path=directory+'/protocol.vive'
        if planned:
            query=receipt(variant+'-provider-query',['$VIVE_ROOT/surface/vive','core-api',path,
                '--lake','$LAKE','--core-query','compiled'])
            interface=json.loads(query['stdout'])
            # Literal expected call boundaries; do not invoke the planner under
            # test to manufacture this evidence oracle.
            expected={
                'late_ack':[('slot','slice',True,True,True,None),('late','LateAck',True,False,True,'slot'),
                    ('notice','Receipt',True,False,False,'slot'),('done','Settled',False,True,False,'slot')],
                'recycle':[('slot','slice',True,True,True,None),('done','Settled',True,False,False,'slot'),
                    ('next','Ready',False,True,False,'slot')],
                'close_ready':[('slot','slice',True,True,True,None),('ready','Ready',True,False,False,'slot')]}
            if generation:
                expected['fixture_read_generation']=[('slot','slice',True,True,True,None),
                    ('ready','Ready',True,True,True,'slot'),('value','word',False,True,True,None)]
            if ambient:
                expected['fixture_measure_root']=[('slot','slice',True,True,True,None),
                    ('size','word',False,True,True,None)]
            for name,fields in expected.items():
                procs=[p for p in interface['procedures'] if p['name']==name]; assert len(procs)==1
                proc=procs[0]
                assert not any(proc[k] for k in ('params','keyParams','orderParams'))
                assert not proc.get('finiteDomains')
                actual=[(f['name'],f['ty'].get('name',f['ty']['kind']),f['entry'],f['ok'],f['err'],f.get('loanFrom'))
                        for f in proc['formals']]
                assert actual==fields
                for field in proc['formals']:
                    assert all(type(field[edge]) is bool for edge in ('entry','ok','err'))
                    assert not field.get('loanFromAny') and not field.get('pairedFrom')
                    ty=field['ty']
                    if ty['kind']=='slice': assert ty=={'kind':'slice','element':{'kind':'word'}}
                    elif ty['kind']=='word': assert ty=={'kind':'word'}
                    elif ty['kind']=='nominal':
                        args=[{'kind':'nominal','name':'Ack','arguments':[]}] if ty['name']=='Receipt' else []
                        assert ty=={'kind':'nominal','name':ty['name'],'arguments':args}
                        nominals=[n for n in interface['nominals'] if n['name']==ty['name']]
                        assert len(nominals)==1
                        nominal=nominals[0]
                        assert not nominal['constructible'] and not nominal['hostOwned'] and not nominal.get('fields')
                        assert nominal['anchor']==nominal['anchorView']=={'kind':'slice','element':{'kind':'word'}}
        if public_source:
            checked=receipt(variant+'-surface-check',['$VIVE_ROOT/surface/vive','check',directory+'/client.surface.vive',
                '--core-library',path,'--core-query','compiled','--lake','$LAKE'])
            result=json.loads(checked['stdout'])
            assert result['private_unit_profile']=='private-nested-operation-continuation'
            assert result['core_admission']=='not-run'
            emitted=receipt(variant+'-surface-emit',['$VIVE_ROOT/surface/vive','emit-core-unit',directory+'/client.surface.vive',
                '--entry','finish','--core-library',path,'--core-query','compiled','--lake','$LAKE',
                '--output',directory+'/emitted.vive','--map',directory+'/client.map.json'])
            assert emitted['stdout']==''
        receipt(variant+'-check',[core+'/.lake/build/bin/vive','check',path])
        label=variant+'-reference'; observed_keys.add(label)
        row=receipt(label,['$LAKE','env','lean','--run','$VIVE_ROOT/surface/tests/results/Reference.lean',
            path,'fixture_observe',*[f"{c['generation']},{c['stale']}" for c in cases]])
        actual=record['observations'][label]
        assert actual==[json.loads(s) for s in row['stdout'].splitlines()] and len(actual)==len(cases)
        differs=[]
        for case,result in zip(cases,actual,strict=True):
            assert result['ok'] is True and result['fault'] is None
            assert result['inputs']==[case['generation'],case['stale']]
            if result['words']!=case['words']: differs.append(case['id'])
        assert differs==([] if variant=='baseline' else mutations[variant])
        exported=receipt(variant+'-export',[core+'/.lake/build/bin/nativeC','export',path,'fixture_observe','vive_settle_observe'])
        assert exported['stdout']=='Generated C remains outside Git.' and exported['stdout_bytes']>0
        for profile in profiles if variant=='baseline' else ('clang_O2',):
            prefix=variant+'-'+profile; observed_keys.add(prefix); binary=directory+'/'+profile+'.bin'
            receipt(prefix+'-cc',[cc,'-std=c11',*profiles[profile],'-I',core+'/runtime',
                '-I',directory,scope+'/observer.c','-o',binary])
            rows=record['observations'][prefix]
            expected_pairs=[(denied,c) for denied in ((0,1) if variant=='baseline' else (0,)) for c in cases]
            assert len(rows)==len(expected_pairs); differs=[]
            for row,(denied,case) in zip(rows,expected_pairs,strict=True):
                assert row['case']==case['id'] and row['denied']==denied
                cmd=receipt(prefix+'-'+case['id']+'-'+str(denied),
                    [binary,str(case['generation']),str(case['stale']),str(denied)])
                actual=row['observed']; assert json.loads(cmd['stdout'])==actual
                expected=corpus['allocation_denied'] if denied else dict(ok=True,words=case['words'],**corpus['allocation_allowed'])
                if variant=='baseline': assert actual==expected
                else:
                    assert {k:v for k,v in actual.items() if k!='words'}=={k:v for k,v in expected.items() if k!='words'}
                    if actual['words']!=case['words']: differs.append(case['id'])
            if variant!='baseline': assert differs==mutations[variant]
    assert set(receipts)==wanted and set(record['observations'])==observed_keys
    assert record['reference_observations']==len(cases) and record['native_observations']==6*len(cases)
    assert record['mutant_reference_observations']==record['mutant_native_observations']==len(cases)*len(mutations)
