"""Validate archived callee-refusal transcripts against the original receivers."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SETTLEMENT = HERE.parent
ROOT = HERE.parents[4]

from surface.tests.operations.retire.evidence import commands, passed

PROFILES={'clang_O0':['-O0'],'clang_O2':['-O2'],
    'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
ENVIRONMENT={'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'}


def groups(corpus, *, source=False, public_source=False):
    source_mode='public-source' if public_source else 'experimental-source'
    for profile in corpus['profiles']:
        for mode in ([source_mode] if source else corpus['client_modes']):
            yield profile,mode,None
    for mutant in corpus['mutation_controls']:
        yield next(p for p in corpus['profiles'] if p['id']==mutant['profile']),(source_mode if source else mutant['client']),mutant


def validate(record, *, source=False, named_results=False, result_row=False, provider_scoped=False, source_module=False, public_source=False):
    """Check every command against preimplementation behavior, without planning."""
    assert __debug__ and record['status']=='passed' and not record['working_changes']
    assert record['source_revision']==record['core_tools_built_from']
    assert not (named_results or result_row or provider_scoped) or source
    assert sum((named_results,result_row,provider_scoped))<=1
    expected_scope=('parsed experimental source forced ordinary exits; no public Surface nesting' if source else
                    'internal-plan and hand-Core forced ordinary exits; no public Surface nesting')
    if named_results:expected_scope='named result source forced ordinary exits; no public Surface nesting'
    if result_row:expected_scope='canonical result row forced ordinary exits; no public Surface nesting'
    if provider_scoped:expected_scope='provider-scoped row forced ordinary exits; no public Surface nesting'
    if public_source:
        assert source and provider_scoped and not source_module and record['entry_route']=='normal public CLI'
        expected_scope='public module provider-scoped forced ordinary exits'
    elif source_module:
        assert source and provider_scoped and record['entry_route']=='modules.load(experimental_nested=True)'
        expected_scope='internal module provider-scoped forced ordinary exits; no public Surface nesting'
    else:assert 'entry_route' not in record
    assert record['scope']==expected_scope
    assert record['environment']==ENVIRONMENT
    corpus=json.loads((HERE/'continuations.json').read_text())
    receipts=commands(record,'label'); wanted=set()

    def row(label,argv):
        wanted.add(label); result=receipts[label]; passed(result); assert result['argv']==list(map(str,argv)); return result

    cc=receipts['clang-version']['argv'][0]
    assert 'clang version' in row('clang-version',[cc,'--version'])['stdout'].lower()
    totals={'reference':0,'native':0,'mutant_reference':0,'mutant_native':0}
    for profile,mode,mutant in groups(corpus,source=source,public_source=public_source):
        key=(mutant['id'] if mutant else profile['id'])+'-'+mode
        directory='$RUNS/'+key; path=directory+'/protocol.vive'
        fixtures=SETTLEMENT/'generation' if profile['generation'] else SETTLEMENT
        cases=json.loads((fixtures/'cases.json').read_text())
        query=row(key+'-query',['$VIVE_ROOT/surface/vive','core-api',path,'--lake','$LAKE','--core-query','compiled'])
        metadata=json.loads(query['stdout'])
        assert {'late_ack','recycle','close_ready'} <= {p['name'] for p in metadata['procedures']}
        if public_source:
            checked=row(key+'-surface-check',['$VIVE_ROOT/surface/vive','check',directory+'/candidate.vive',
                '--core-library',path,'--core-query','compiled','--lake','$LAKE'])
            checked=json.loads(checked['stdout'])
            assert checked['private_unit_profile']=='private-nested-operation-continuation'
            assert checked['core_admission']=='not-run'
            emitted=row(key+'-surface-emit',['$VIVE_ROOT/surface/vive','emit-core-unit',directory+'/candidate.vive',
                '--entry','finish','--core-library',path,'--core-query','compiled','--lake','$LAKE',
                '--output',directory+'/emitted.vive','--map',directory+'/client.map.json'])
            assert emitted['stdout']==''
        row(key+'-check',['$VIVE_ROOT/core/.lake/build/bin/vive','check',path])
        reference=row(key+'-reference',['$LAKE','env','lean','--run',
            '$VIVE_ROOT/surface/tests/results/Reference.lean',path,'fixture_observe',
            *[f"{c['generation']},{c['stale']}" for c in cases['cases']]])
        observations=[json.loads(s) for s in reference['stdout'].splitlines()]
        assert len(observations)==len(cases['cases'])
        differs=[]
        for case,observed in zip(cases['cases'],observations,strict=True):
            assert observed['ok'] is True and observed['fault'] is None
            assert observed['inputs']==[case['generation'],case['stale']]
            if observed['words']!=case['words']: differs.append(case['id'])
        assert differs==(mutant['different_cases'] if mutant else [])
        totals['mutant_reference' if mutant else 'reference']+=len(observations)
        exported=row(key+'-export',['$VIVE_ROOT/core/.lake/build/bin/nativeC','export',path,'fixture_observe','vive_settle_observe'])
        assert exported['stdout']=='Generated C remains outside Git.' and exported['stdout_bytes']>0
        for native,flags in (PROFILES.items() if not mutant else [('clang_O2',PROFILES['clang_O2'])]):
            binary=directory+'/'+native+'.bin'
            scope='$VIVE_ROOT/'+str(fixtures.relative_to(ROOT))
            row(key+'-'+native+'-cc',[cc,'-std=c11',*flags,'-I','$VIVE_ROOT/core/runtime',
                '-I',directory,scope+'/observer.c','-o',binary])
            differs=[]
            for denied in ((0,1) if not mutant else (0,)):
                for case in cases['cases']:
                    receipt=row(key+'-'+native+'-'+case['id']+'-'+str(denied),
                        [binary,case['generation'],case['stale'],denied])
                    actual=json.loads(receipt['stdout'])
                    expected=cases['allocation_denied'] if denied else dict(ok=True,words=case['words'],**cases['allocation_allowed'])
                    if not mutant: assert actual==expected
                    else:
                        assert {k:v for k,v in actual.items() if k!='words'}=={k:v for k,v in expected.items() if k!='words'}
                        if actual['words']!=case['words']: differs.append(case['id'])
                    totals['mutant_native' if mutant else 'native']+=1
            if mutant: assert differs==mutant['different_cases']
    assert set(receipts)==wanted
    assert record['counts']==totals
    return totals
