"""Validate independent settlement observations and actual command receipts."""
import json
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE=Path(__file__).resolve().parent


def validate(record, *, generation=False):
    assert __debug__, 'qualification requires assertions'
    assert record['status']=='passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}',record['source_revision'])
    assert record['source_revision']==record['core_tools_built_from']
    assert record['source_kind']==('instrumented hand-Core generation holdout' if generation
                                  else 'hand-Core settlement; no Surface nested-call admission')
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
