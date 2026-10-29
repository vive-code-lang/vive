#!/usr/bin/env python3
"""Execute frozen callee-refusal continuations through unchanged receivers."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
SETTLEMENT=HERE.parent
ROOT=HERE.parents[4]
CORE=ROOT/'core'
sys.path.insert(0,str(ROOT))

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_trees import derive, emit_private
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


def main():
    if not __debug__: raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--source',action='store_true',help='run parsed frozen sources and source mutations against the original receiver')
    parser.add_argument('--named-results',action='store_true',help='run the explicit named-result control sources')
    parser.add_argument('--result-row',action='store_true',help='run the canonical result-row control sources')
    parser.add_argument('--provider-scoped',action='store_true',help='run the lexical checked-provider controls')
    parser.add_argument('--source-module',action='store_true',help='use the internal module loader gate')
    parser.add_argument('--public-source',action='store_true',help='require normal CLI check/emission with no internal fallback')
    args=parser.parse_args()
    if args.source_module and not args.provider_scoped:parser.error('--source-module requires --provider-scoped')
    if args.public_source and (not args.provider_scoped or args.source_module):
        parser.error('--public-source requires --provider-scoped without --source-module')
    if (args.named_results or args.result_row or args.provider_scoped) and not args.source:parser.error('result profiles require --source')
    if sum((args.named_results,args.result_row,args.provider_scoped))>1:parser.error('select one result profile')
    result_mode='scoped-row' if args.provider_scoped else 'canonical-row' if args.result_row else 'named' if args.named_results else 'positional-control'
    out=args.artifacts.resolve(); out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert tools==revision,'qualify source and tools at the same checkpoint'
    status=['git','status','--porcelain','--','surface/compiler','surface/tests/operations/settlement',
            'surface/tests/results/Reference.lean','core']
    if args.public_source:status+=['surface/tools']
    changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines()
    assert not changes,'commit the receiver and planner first'
    corpus=json.loads((HERE/'continuations.json').read_text())
    frozen=json.loads((HERE/'cases.json').read_text())
    sources=HERE/'source/scoped' if args.provider_scoped else HERE/'source/row' if args.result_row else HERE/'source/named' if args.named_results else HERE/'source'
    source_corpus=json.loads((sources/'continuations.json').read_text())
    report=dict(status='running',source_revision=revision,core_tools_built_from=tools,
        working_changes=changes,scope='internal-plan and hand-Core forced ordinary exits; no public Surface nesting',
        environment=ENVIRONMENT,commands=[],counts={'reference':0,'native':0,'mutant_reference':0,'mutant_native':0})
    if args.source:report['scope']='parsed experimental source forced ordinary exits; no public Surface nesting'
    if args.named_results:report['scope']='named result source forced ordinary exits; no public Surface nesting'
    if args.result_row:report['scope']='canonical result row forced ordinary exits; no public Surface nesting'
    if args.provider_scoped:report['scope']='provider-scoped row forced ordinary exits; no public Surface nesting'
    if args.source_module:
        report['scope']='internal module provider-scoped forced ordinary exits; no public Surface nesting'
        report['entry_route']='modules.load(experimental_nested=True)'
    if args.public_source:
        report['scope']='public module provider-scoped forced ordinary exits'
        report['entry_route']='normal public CLI'

    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')

    def run(label,argv,export=False):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,capture_output=True,text=True,
                              env={**os.environ,**ENVIRONMENT},timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        receipt=dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=result.returncode,
                     stdout=norm(result.stdout),stderr=norm(result.stderr))
        if export:receipt.update(stdout='Generated C remains outside Git.',stdout_bytes=len(result.stdout.encode()))
        report['commands'].append(receipt);save();assert result.returncode==0 and not result.stderr,(label,result.stderr)
        return result.stdout

    save()
    try:
        cc=shutil.which('clang'); assert cc,'Clang required'
        run('clang-version',[cc,'--version'])
        for profile,mode,mutant in groups(corpus,source=args.source,public_source=args.public_source):
            key=(mutant['id'] if mutant else profile['id'])+'-'+mode
            directory=out/key;directory.mkdir();path=directory/'protocol.vive'
            fixtures=SETTLEMENT/'generation' if profile['generation'] else SETTLEMENT
            cases=json.loads((fixtures/'cases.json').read_text())
            provider=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
            if profile['generation']:provider+='\n'+(fixtures/'provider.vive.inc').read_text()
            for name in profile['procedures_return_err']:
                start=provider.index('proc '+name+' in');end=provider.index('\nend',start)
                body=provider[start:end];assert body.count('  return ok')==1
                provider=provider[:start]+body.replace('  return ok','  return err')+provider[end:]
            path.write_text(provider)
            interface=json.loads(run(key+'-query',[ROOT/'surface/vive','core-api',path,'--lake',lake,'--core-query','compiled']))
            client=(fixtures/'direct.vive').read_text();forward=(fixtures/'forward.vive.inc').read_text()
            if mode=='internal-plan':
                tree=deepcopy(frozen['generation' if profile['generation'] else 'baseline'])
                if mutant:
                    changed=0
                    def mutate(actions):
                        nonlocal changed
                        for action in actions:
                            if 'call' not in action:continue
                            if mutant['id']=='wrong-close-refusal-result' and action['call']=='close_ready':
                                assert action['err'][0]=={'set':'reused','value':1}
                                action['err'][0]['value']=0;changed+=1
                            elif mutant['id']=='erase-observer-refusal-word' and action['call']=='fixture_read_generation':
                                action['err'].insert(0,{'set':'following','value':0});changed+=1
                            mutate(action['ok']);mutate(action['err'])
                    mutate(tree['arms']['ok']);assert changed>0
                client='import protocol.vive\n\n'+emit_private(derive(CoreLibrary(path,interface),tree['operation'],tree['arms']),'finish')
            elif mode in ('experimental-source','public-source'):
                from surface.compiler.operation_source import probe
                filename=(source_corpus['mutation_clients'][mutant['id']] if mutant else
                          source_corpus['baseline_clients']['generation' if profile['generation'] else 'settlement'])
                candidate=sources/filename
                library=CoreLibrary(path,interface,output_directory=directory)
                if args.public_source:
                    authored=directory/'candidate.vive';authored.write_text(candidate.read_text())
                    emitted=directory/'emitted.vive';mapping=directory/'client.map.json'
                    checked=json.loads(run(key+'-surface-check',[ROOT/'surface/vive','check',authored,
                        '--core-library',path,'--core-query','compiled','--lake',lake]))
                    assert checked['private_unit_profile']=='private-nested-operation-continuation'
                    assert checked['core_admission']=='not-run'
                    run(key+'-surface-emit',[ROOT/'surface/vive','emit-core-unit',authored,'--entry','finish',
                        '--core-library',path,'--core-query','compiled','--lake',lake,'--output',emitted,'--map',mapping])
                    client=emitted.read_text();mappings=json.loads(mapping.read_text())['mappings']
                elif args.source_module:
                    from surface.compiler.modules import load
                    from surface.compiler.operation_units import emit_unit
                    authored=directory/'candidate.vive';authored.write_text(candidate.read_text())
                    checked=load(authored,library,experimental_nested=True)
                    client,mappings=emit_unit(checked,'finish')
                else:
                    unit=probe(candidate.read_text(),library,source_name=str(candidate.relative_to(ROOT)),result_mode=result_mode)
                    client,mappings=unit.emit()
                (directory/'client.map.json').write_text(json.dumps(mappings,indent=2)+'\n')
            if mode!='hand-Core':
                assert forward.count('call finish ')==1;forward=forward.replace('call finish ','call surface_finish ')
            path.write_text(provider+'\n'+(fixtures/'driver.vive.inc').read_text())
            (directory/'client.vive').write_text(client+'\n'+forward)
            run(key+'-check',[CORE/'.lake/build/bin/vive','check',path])
            run(key+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                path,'fixture_observe',*[f"{c['generation']},{c['stale']}" for c in cases['cases']]])
            report['counts']['mutant_reference' if mutant else 'reference']+=len(cases['cases'])
            (directory/'generated.c').write_text(run(key+'-export',[CORE/'.lake/build/bin/nativeC',
                'export',path,'fixture_observe','vive_settle_observe'],export=True))
            for native,flags in (PROFILES.items() if not mutant else [('clang_O2',PROFILES['clang_O2'])]):
                binary=directory/(native+'.bin')
                run(key+'-'+native+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime','-I',directory,fixtures/'observer.c','-o',binary])
                for denied in ((0,1) if not mutant else (0,)):
                    for case in cases['cases']:
                        run(key+'-'+native+'-'+case['id']+'-'+str(denied),[binary,case['generation'],case['stale'],denied])
                        report['counts']['mutant_native' if mutant else 'native']+=1
        assert subprocess.check_output(status,cwd=ROOT,text=True).splitlines()==changes
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==revision
        report['status']='passed';validate(report,source=args.source,named_results=args.named_results,result_row=args.result_row,provider_scoped=args.provider_scoped,source_module=args.source_module,public_source=args.public_source);save();print('PASS:',report['counts'])
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
