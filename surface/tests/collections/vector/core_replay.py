#!/usr/bin/env python3
"""Qualify handwritten Core controls with the same vector value/allocation oracle."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('lake','cc','core-tools-built-from'):parser.add_argument('--'+name,required=True)
    for name in ('artifacts','report'):parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=Path(shutil.which(args.lake) or args.lake).absolute();cc=shutil.which(args.cc)
    if not cc:raise RuntimeError('Native compiler required')
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',freeze='61e26a79',core_tools_built_from=args.core_tools_built_from,
                reference={},native={},controls=[],commands=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True);temporary=args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(args.report)
    def run(label,argv,stdin=None):
        r=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,input=stdin,timeout=180)
        (out/(label+'.stdout')).write_text(r.stdout);(out/(label+'.stderr')).write_text(r.stderr)
        report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=r.returncode,stderr_bytes=len(r.stderr.encode())))
        if r.returncode:raise RuntimeError(label+': '+r.stderr[-1500:])
        return r
    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0
        return {k:subprocess.check_output(['git','rev-parse',v],cwd=ROOT,text=True).strip() for k,v in [('commit','HEAD'),('tree','HEAD^{tree}') ]}
    def expected_reference(case):
        return {k:case['expected'][k] for k in ('status','words','allocation_attempts')}|dict(elements_held=0,fault=None)
    def reference(label,path,cases):
        return [json.loads(line) for line in run(label,[lake,'env','lean','--run',HERE/'Reference.lean',path,
            *[','.join(map(str,c['inputs']))+'/'+str(c['deny_allocation']) for c in cases]]).stdout.splitlines()]
    def native(label,path,cases,flags):
        directory=out/label;directory.mkdir();unit=directory/'unit.c';binary=directory/'observe'
        unit.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_vector']).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime','-I',directory,HERE/'observer.c','-o',binary])
        stdin=''.join(' '.join(map(str,c['inputs']+[c['deny_allocation']]))+'\n' for c in cases)
        result=run(label,[binary],stdin)
        if label.endswith('-sanitized'):assert not result.stderr
        return [json.loads(line) for line in result.stdout.splitlines()]
    save()
    try:
        report['source_state_start']=state()
        run('core-source-identity',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        report['compiler']=run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        cases=json.loads((HERE/'cases.json').read_text())['cases']
        for arm in ('direct','adapter'):
            source=HERE/('core-'+arm+'.vive');run(arm+'-admit',[CORE/'.lake/build/bin/vive','check',source])
            actual=reference(arm+'-reference',source,cases);assert actual==[expected_reference(c) for c in cases]
            report['reference'][arm]=[dict(id=c['id'],observed=r) for c,r in zip(cases,actual)];save()
            for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                actual=native(arm+'-'+profile,source,cases,flags);assert actual==[c['expected'] for c in cases]
                report['native'][arm+'-'+profile]=[dict(id=c['id'],observed=r) for c,r in zip(cases,actual)];save()
            for mutation,case_id in [('wrong-head','one'),('missing-guard','bad-count')]:
                label=arm+'-'+mutation;text=source.read_text()
                for old,new in [('import ../../../../core/std/owned_vector.vive','import '+os.path.relpath(CORE/'std/owned_vector.vive',out)),
                                ('import library.vive','import '+os.path.relpath(HERE/'library.vive',out))]:text=text.replace(old,new)
                before,after=('  select.eq head drained 0 item head','  set head 0') if mutation=='wrong-head' else ('  le count 17 ?\n','')
                assert text.count(before)==1;text=text.replace(before,after);path=out/(label+'.vive');path.write_text(text)
                run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path]);case=next(c for c in cases if c['id']==case_id)
                ref=reference(label+'-reference',path,[case])[0];actual=native(label+'-native',path,[case],['-O2'])[0]
                wrong=case['expected']|dict(words=[0,2,0,1]) if mutation=='wrong-head' else dict(status='returned',words=[0,153,17,18],allocation_attempts=4,requested_bytes=[32,64,128,256],successful_allocations=4,released_blocks=4,live_blocks=0)
                expected_ref={k:wrong[k] for k in ('status','words','allocation_attempts')}|dict(elements_held=0,fault=None)
                assert actual==wrong and actual!=case['expected'] and ref==expected_ref and ref!=expected_reference(case)
                report['controls'].append(dict(id=label,case=case_id,admitted=True,detected=True,native=actual,reference=ref));save()
            print(arm,'passed',len(cases),'Reference /',len(cases)*3,'native',flush=True)
        report['source_state_end']=state();assert report['source_state_start']==report['source_state_end']
        report.update(status='passed',reference_count=sum(map(len,report['reference'].values())),native_count=sum(map(len,report['native'].values())))
    except Exception as e:report.update(status='failed',error=str(e));raise
    finally:save()


if __name__=='__main__':main()
