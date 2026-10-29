#!/usr/bin/env python3
"""Qualify the hand-Core settlement client without changing earlier receivers."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'


def main():
    if not __debug__:
        raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--generation',action='store_true',help='separate observed-generation holdout; baseline remains unchanged')
    parser.add_argument('--planned',action='store_true',help='emit an internal nested-call plan from fresh checked metadata; no public source admission')
    parser.add_argument('--ambient',action='store_true',help='retain Settled across a public read-only test helper; uses the original settlement receiver')
    parser.add_argument('--ambient-refusal',action='store_true',help='force the read-only helper to take its declared err exit')
    parser.add_argument('--declared-results',action='store_true',help='qualify declared word order and exact transfer with the generation receiver')
    parser.add_argument('--source',choices=('inferred','explicit','generation','ambient'),help='parse an isolated experimental source candidate; public loader remains closed')
    parser.add_argument('--named-results',action='store_true',help='qualify the explicit named-result repair instead of the positional control')
    parser.add_argument('--result-row',action='store_true',help='qualify the canonical named-result row')
    parser.add_argument('--provider-scoped',action='store_true',help='qualify lexical calls inside the checked provider')
    parser.add_argument('--source-module',action='store_true',help='qualify the internal module loader gate; no public CLI admission')
    parser.add_argument('--public-source',action='store_true',help='require normal CLI emission; fails until public admission, with no internal fallback')
    args=parser.parse_args()
    if args.source_module and not args.provider_scoped:parser.error('--source-module requires --provider-scoped')
    if args.public_source and (not args.provider_scoped or args.source_module):
        parser.error('--public-source requires --provider-scoped without --source-module')
    if (args.named_results or args.result_row or args.provider_scoped) and not args.source: parser.error('result profiles require --source')
    if sum((args.named_results,args.result_row,args.provider_scoped))>1: parser.error('select one result profile')
    result_mode='scoped-row' if args.provider_scoped else 'canonical-row' if args.result_row else 'named' if args.named_results else 'positional-control'
    if args.ambient and args.generation: parser.error('--ambient and --generation are separate receivers')
    if args.ambient_refusal and not args.ambient: parser.error('--ambient-refusal requires --ambient')
    if args.declared_results and not (args.planned and args.generation):
        parser.error('--declared-results requires --planned --generation')
    if args.source and (not args.planned or args.declared_results or
                        args.generation != (args.source=='generation') or args.ambient != (args.source=='ambient')):
        parser.error('--source requires --planned and matching generation/ambient profile, without declared-results')
    out=args.artifacts.resolve(); out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    subprocess.run(['git','diff','--exit-code',tools,'--','core'],cwd=ROOT,check=True,capture_output=True)
    status=['git','status','--porcelain','--','surface/tests/operations/settlement','surface/tests/results/Reference.lean','core']
    if args.planned: status += ['surface/compiler']
    if args.public_source: status += ['surface/tools']
    fixtures=HERE/'generation' if args.generation else HERE
    client_fixtures=HERE/'nested/ambient' if args.ambient else fixtures
    report=dict(status='running',source_kind=(('internal nested-call ambient-duty plan' if args.planned else
        'hand-Core ambient-duty settlement') if args.ambient else ('internal nested-call generation plan' if args.generation else
        'internal nested-call settlement plan') if args.planned else 'instrumented hand-Core generation holdout' if args.generation
        else 'hand-Core settlement; no Surface nested-call admission'),
        source_revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        core_tools_built_from=tools,working_changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines(),
        commands=[],observations={})
    if args.declared_results: report['source_kind']='internal declared-word generation plan'
    if args.source: report['source_kind']=('experimental named-result source: ' if args.named_results else 'experimental nested source: ')+args.source
    if args.result_row: report['source_kind']='experimental canonical-result row: '+args.source
    if args.provider_scoped: report['source_kind']='experimental provider-scoped row: '+args.source
    if args.source_module:
        report['source_kind']='experimental module provider-scoped row: '+args.source
        report['entry_route']='modules.load(experimental_nested=True)'
    if args.public_source:
        report['source_kind']='public module provider-scoped row: '+args.source
        report['entry_route']='normal public CLI'
    if args.ambient_refusal: report['source_kind']+=' (forced helper refusal)'
    cases=json.loads((fixtures/'cases.json').read_text())

    def save():
        temp=out/'report.tmp'; temp.write_text(json.dumps(report,indent=2)+'\n'); temp.replace(out/'report.json')

    def run(label,argv,export=False):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout); (out/(label+'.stderr')).write_text(result.stderr)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        row=dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=result.returncode,
                 stdout=norm(result.stdout),stderr=norm(result.stderr))
        if export: row.update(stdout='Generated C remains outside Git.',stdout_bytes=len(result.stdout.encode()))
        report['commands'].append(row); save()
        assert result.returncode==0 and not result.stderr,(label,result.stderr)
        return result.stdout

    save()
    try:
        if args.planned:
            assert not report['working_changes'], 'commit the planner and receiver before qualification'
            sys.path.insert(0,str(ROOT))
            from surface.compiler.core_calls import CoreLibrary
            from surface.compiler.operation_trees import derive, emit_private
            from copy import deepcopy
            frozen=json.loads((HERE/'nested/cases.json').read_text())['generation' if args.generation else 'baseline']
            if args.ambient: frozen=json.loads((client_fixtures/'cases.json').read_text())['plan']
            result_words=()
            if args.declared_results:
                declared=json.loads((HERE/'nested/source/result-frames.json').read_text())
                frozen=declared['plan'];result_words=declared['result_words']
        cc=shutil.which('clang'); assert cc,'Clang required; no skipped native stage'
        run('clang-version',[cc,'--version'])
        provider=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
        if args.generation: provider+='\n'+(fixtures/'provider.vive.inc').read_text()
        if args.ambient:
            helper=(client_fixtures/'provider.vive.inc').read_text()
            if args.ambient_refusal:
                assert helper.count('  return ok')==1
                helper=helper.replace('  return ok','  return err')
            provider+='\n'+helper
        client=(client_fixtures/'direct.vive').read_text()
        start=provider.index('proc late_ack in'); end=provider.index('\nend',start)
        body=provider[start:end]; guard='  call matches p n else wrong\n'; assert body.count(guard)==1
        stale_provider=provider[:start]+body.replace(guard,'')+provider[end:]
        assert client.count('  set reused 1')==1
        variants={'baseline':(provider,client),
            'claim-retired-after-reuse':(provider,client.replace('  set reused 1','  set reused 0')),
            'accept-stale-ack':(stale_provider,client)}
        if args.generation:
            assert provider.count('  add n n 1')==1
            variants['constant-generation']=(provider.replace('  add n n 1','  set n 1'),client)
        profiles={'clang_O0':['-O0'],'clang_O2':['-O2'],
            'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
        for label,(library,source) in variants.items():
            directory=out/label; directory.mkdir()
            path=directory/'protocol.vive'
            forward=(fixtures/'forward.vive.inc').read_text()
            if args.planned:
                path.write_text(library)
                interface=json.loads(run(label+'-provider-query',[ROOT/'surface/vive','core-api',path,
                    '--lake',lake,'--core-query','compiled']))
                if args.source:
                    from surface.compiler.operation_source import probe
                    candidate=HERE/'nested/source'
                    if args.named_results: candidate=candidate/'named'
                    if args.result_row: candidate=candidate/'row'
                    if args.provider_scoped: candidate=candidate/'scoped'
                    candidate=candidate/(args.source+'.vive')
                    authored=candidate.read_text()
                    if label=='claim-retired-after-reuse':
                        old,new=('reused:1','reused:0') if result_mode!='positional-control' else ('return (1','return (0')
                        assert authored.count(old)==1
                        authored=authored.replace(old,new)
                    checked_library=CoreLibrary(path,interface,output_directory=directory)
                    if args.public_source:
                        authored_path=directory/'client.surface.vive';authored_path.write_text(authored)
                        emitted_path=directory/'emitted.vive';mapping_path=directory/'client.map.json'
                        checked=json.loads(run(label+'-surface-check',[ROOT/'surface/vive','check',authored_path,
                            '--core-library',path,'--core-query','compiled','--lake',lake]))
                        assert checked['private_unit_profile']=='private-nested-operation-continuation'
                        assert checked['core_admission']=='not-run'
                        run(label+'-surface-emit',[ROOT/'surface/vive','emit-core-unit',authored_path,
                            '--entry','finish','--core-library',path,'--core-query','compiled','--lake',lake,
                            '--output',emitted_path,'--map',mapping_path])
                        source=emitted_path.read_text();mappings=json.loads(mapping_path.read_text())['mappings']
                    elif args.source_module:
                        from surface.compiler.modules import load
                        from surface.compiler.operation_units import emit_unit
                        authored_path=directory/'client.surface.vive';authored_path.write_text(authored)
                        checked=load(authored_path,checked_library,experimental_nested=True)
                        source,mappings=emit_unit(checked,'finish')
                    else:
                        unit=probe(authored,checked_library,source_name=str(candidate.relative_to(ROOT)),result_mode=result_mode)
                        source,mappings=unit.emit()
                    (directory/'client.map.json').write_text(json.dumps(mappings,indent=2)+'\n')
                else:
                    tree=deepcopy(frozen)
                if not args.source and label=='claim-retired-after-reuse':
                    changed=0
                    def wrong_reuse(actions):
                        nonlocal changed
                        for action in actions:
                            if action=={'set':'reused','value':1}:
                                action['value']=0; changed+=1
                            if 'call' in action:
                                wrong_reuse(action['ok']); wrong_reuse(action['err'])
                    wrong_reuse(tree['arms']['ok']); assert changed>0
                if not args.source:
                    plan=derive(CoreLibrary(path,interface),tree['operation'],tree['arms'],result_words=result_words)
                    source='import protocol.vive\n\n'+emit_private(plan,'finish')
                assert forward.count('call finish ')==1
                forward=forward.replace('call finish ','call surface_finish ')
            path.write_text(library+'\n'+(fixtures/'driver.vive.inc').read_text())
            (directory/'client.vive').write_text(source+'\n'+forward)
            run(label+'-check',[CORE/'.lake/build/bin/vive','check',path])
            raw=run(label+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                path,'fixture_observe',*[f"{c['generation']},{c['stale']}" for c in cases['cases']]])
            observations=[json.loads(line) for line in raw.splitlines()]
            assert len(observations)==len(cases['cases'])
            different=[]
            for case,actual in zip(cases['cases'],observations,strict=True):
                assert actual['ok'] and actual['fault'] is None
                assert actual['inputs']==[case['generation'],case['stale']]
                if actual['words']!=case['words']: different.append(case['id'])
            assert different==([] if label=='baseline' else cases['admitted_policy_mutants'][label]),(label,different)
            report['observations'][label+'-reference']=observations
            (directory/'generated.c').write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC',
                'export',path,'fixture_observe','vive_settle_observe'],export=True))
            for profile in profiles if label=='baseline' else ('clang_O2',):
                binary=directory/(profile+'.bin')
                run(label+'-'+profile+'-cc',[cc,'-std=c11',*profiles[profile],'-I',CORE/'runtime',
                    '-I',directory,fixtures/'observer.c','-o',binary])
                rows=[]; different=[]
                for denied in (0,1) if label=='baseline' else (0,):
                    for case in cases['cases']:
                        actual=json.loads(run(label+'-'+profile+'-'+case['id']+'-'+str(denied),
                            [binary,case['generation'],case['stale'],denied]))
                        expected=cases['allocation_denied'] if denied else dict(ok=True,words=case['words'],**cases['allocation_allowed'])
                        if label=='baseline': assert actual==expected,(case['id'],profile,denied,actual)
                        else:
                            assert {k:v for k,v in actual.items() if k!='words'}=={k:v for k,v in expected.items() if k!='words'}
                            if actual['words']!=case['words']: different.append(case['id'])
                        rows.append(dict(case=case['id'],denied=denied,observed=actual))
                if label!='baseline': assert different==cases['admitted_policy_mutants'][label]
                report['observations'][label+'-'+profile]=rows; save()
        assert report['working_changes']==subprocess.check_output(status,cwd=ROOT,text=True).splitlines()
        if args.planned:
            assert report['source_revision']==subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
        count=len(cases['cases']); mutants=(len(variants)-1)*count
        report.update(status='passed',reference_observations=count,native_observations=count*6,
            mutant_reference_observations=mutants,mutant_native_observations=mutants,
            limits=cases['limits'])
        if args.planned:
            report['limits']='Internal emitted tree only, not parsed Surface nesting. '+cases['limits']
        if args.source:
            report['limits']='Isolated parsed source experiment, not admitted by the public Surface loader. '+cases['limits']
        save(); print(f'PASS: {report["source_kind"]}; {count} Reference/{count*6} native and policy mutants ({mutants}/{mutants})')
    except BaseException:
        report['status']='failed'; save(); raise


if __name__=='__main__': main()
