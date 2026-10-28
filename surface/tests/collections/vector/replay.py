#!/usr/bin/env python3
"""Qualify a real typed Core vector through Surface and an independent allocator."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'
CONTRACT=json.loads((HERE/'cases.json').read_text())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('lake','cc','core-tools-built-from'):parser.add_argument('--'+name,required=True)
    for name in ('artifacts','report'):parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=Path(shutil.which(args.lake) or args.lake).absolute();cc=shutil.which(args.cc)
    if not cc:raise RuntimeError('Native compiler required; no skipped pass')
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',freeze='61e26a79',core_tools_built_from=args.core_tools_built_from,
                reference={},native={},refusals=[],controls=[],commands=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv,code=0,stdin=None):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,input=stdin,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=result.returncode,
            stdout_bytes=len(result.stdout.encode()),stderr_bytes=len(result.stderr.encode())))
        if result.returncode!=code:raise RuntimeError(label+': '+str(result.returncode)+': '+result.stderr[-1500:])
        return result
    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0
        return {k:subprocess.check_output(['git','rev-parse',v],cwd=ROOT,text=True).strip()
                for k,v in [('commit','HEAD'),('tree','HEAD^{tree}') ]}
    def emit(label,strategy,library):
        path=out/(label+'.vive')
        run(label+'-emit',[ROOT/'surface/vive','emit-core-export',HERE/'program.vive','--entry','run',
            '--calls',strategy,'--core-library',library,'--lake',lake,'--output',path])
        run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path]);return path
    def reference(label,path,cases):
        argv=[lake,'env','lean','--run',HERE/'Reference.lean',path]
        argv += [','.join(map(str,case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        return [json.loads(line) for line in run(label,argv).stdout.splitlines()]
    def expected_reference(case):
        expected=case['expected'];return {k:expected[k] for k in ('status','words','allocation_attempts')}|dict(elements_held=0,fault=None)
    def native(label,path,cases,flags,sanitized=False):
        directory=out/label;directory.mkdir();source=directory/'unit.c';binary=directory/'observe'
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_vector']).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime','-I',directory,HERE/'observer.c','-o',binary])
        stdin=''.join(' '.join(map(str,case['inputs']+[case['deny_allocation']]))+'\n' for case in cases)
        result=run(label,[binary],stdin=stdin)
        if sanitized:assert not result.stderr,'Sanitizer execution diagnostics'
        return [json.loads(line) for line in result.stdout.splitlines()]
    save()
    try:
        report['source_state_start']=state()
        run('core-source-identity',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        report['compiler']=run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        library=HERE/'library.vive';source=(HERE/'program.vive').read_text();cases=CONTRACT['cases']
        for name,body in {
            'abandon':'return 0;',
            'double-release':'first := release(numbers); second := release(numbers); return 0;',
            'use-after-release':'first := release(numbers); value := pop(numbers); return 0;'
        }.items():
            path=out/(name+'.surface.vive')
            path.write_text(source+'\npub bad(capacity:Count) -> Done { match acquire(capacity) { Err(_) => { return 0; } Ok(numbers) => { '+body+' } } }\n')
            result=run(name,[ROOT/'surface/vive','check',path,'--core-library',library,'--lake',lake],2)
            diagnostic=json.loads(result.stderr)['diagnostic'];assert diagnostic['code']=='S_RESOURCE' and not result.stdout
            report['refusals'].append(dict(id=name,diagnostic=diagnostic))
        for strategy in ('inline','shared'):
            path=emit(strategy,strategy,library)
            observed=reference(strategy+'-reference',path,cases)
            assert observed==[expected_reference(case) for case in cases],(strategy,observed)
            report['reference'][strategy]=[dict(id=case['id'],observed=value) for case,value in zip(cases,observed)];save()
            for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                    'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                label=strategy+'-'+profile;observed=native(label,path,cases,flags,profile=='sanitized')
                assert observed==[case['expected'] for case in cases],(label,observed)
                report['native'][label]=[dict(id=case['id'],observed=value) for case,value in zip(cases,observed)];save()
            for mutation,case_id in CONTRACT['controls'].items():
                label=strategy+'-'+mutation;directory=out/label;directory.mkdir()
                text=library.read_text();old='../../../../core/std/owned_vector.vive'
                assert old in text;text=text.replace(old,os.path.relpath(CORE/'std/owned_vector.vive',directory))
                if mutation=='wrong-pop':
                    before='found:\n  pack numbers data';after='found:\n  set value 0\n  pack numbers data'
                else:
                    before='refused:\n  drop item\n  pack numbers data'
                    after='refused:\n  drop item\n  call vector_clear<word> data -> cleared cleared\ncleared:\n  pack numbers data'
                assert text.count(before)==1;text=text.replace(before,after)
                mutant=directory/'library.vive';mutant.write_text(text)
                changed=emit(label,strategy,mutant);case=next(c for c in cases if c['id']==case_id)
                ref=reference(label+'-reference',changed,[case])[0]
                actual=native(label+'-native',changed,[case],['-O2'])[0]
                wrong_words=[0,0,0,1] if mutation=='wrong-pop' else [2,0,0,0]
                assert ref==expected_reference(case)|dict(words=wrong_words) and ref!=expected_reference(case)
                assert actual==case['expected']|dict(words=wrong_words) and actual!=case['expected']
                report['controls'].append(dict(id=label,case=case_id,admitted=True,detected=True,reference=ref,native=actual));save()
            print(strategy,'passed',len(cases),'Reference /',len(cases)*3,'native',flush=True)
        report['source_state_end']=state();assert report['source_state_start']==report['source_state_end']
        report.update(status='passed',reference_count=sum(map(len,report['reference'].values())),
            native_count=sum(map(len,report['native'].values())),limits=[
                'Monomorphic opaque adapter over existing typed Core vector; no Surface generics, public owners or borrowed elements.',
                'Finite value/allocation/native observations, not a compiler or native-refinement proof.',
                'Release-refusal branch is unreachable under this real adapter and is not an exercised error path.',
                'No source-token, whole-agent, runtime timing or binary-size advantage established.'])
    except Exception as error:report.update(status='failed',error=str(error));raise
    finally:save()


if __name__=='__main__':main()
