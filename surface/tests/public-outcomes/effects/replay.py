#!/usr/bin/env python3
"""Observe public input validation before private physical resource effects."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'
NESTED=ROOT/'surface/tests/resources/nested'
LIBRARY=NESTED/'library.vive'
spec=importlib.util.spec_from_file_location('physical_provider_model',NESTED/'model.py')
model=importlib.util.module_from_spec(spec);spec.loader.exec_module(model)
CONTRACT=json.loads((HERE/'cases.json').read_text())


def cases():
    historical=json.loads((NESTED/'cases.json').read_text())['cases']
    assert len(historical)==CONTRACT['historical_rows']==42
    return [dict(row,inputs=CONTRACT['historical_probe']+row['inputs']+CONTRACT['historical_report'])
            for row in historical]+[dict(row,provider=CONTRACT['provider']) for row in CONTRACT['cases']]


def native_arguments(case):
    control=[]
    for field in ('open_outer','open_inner','read','close_outer','close_inner'):
        value=case['provider'][field]
        control += [int('err' in value),next(iter(value.values())) or 0]
    words=case['inputs']
    return words[2:4]+control+case['provider']['bytes']+words[:2]+words[4:]


def late_guard(text):
    """Move the tag-zero second-payload check to export success cleanup."""
    match=re.search(r'(?ms)^proc surface_export .*?^end$',text);assert match
    body=match[0]
    inputs=re.match(r'proc surface_export in (.*?) ok ',body).group(1).split()
    padding=inputs[6].split(':')[0]
    pattern=rf'(?m)^  eq {padding} 0 else (\w+)\n'
    check=re.search(pattern,body);assert check
    guard=check[0]
    body=body[:check.start()]+body[check.end():]
    body,count=re.subn(r'(?m)^(\w+:\n)((?:  drop \w+\n)+  return ok)$',
                      lambda m:m[1]+guard+m[2],body)
    assert count==1,'one completed-body cleanup block required'
    return text[:match.start()]+body+text[match.end():]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('lake','cc','core-tools-built-from'):parser.add_argument('--'+name,required=True)
    for name in ('artifacts','report'):parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=Path(shutil.which(args.lake) or args.lake).absolute();cc=shutil.which(args.cc)
    if not cc:raise RuntimeError('Native compiler required; no skipped pass')
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',freeze='247a1067',core_tools_built_from=args.core_tools_built_from,
                reference={},native={},grants=[],controls=[],commands=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv,code=0):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit_code=result.returncode,
                    stdout_bytes=len(result.stdout.encode()),stderr_bytes=len(result.stderr.encode())))
        if result.returncode!=code:raise RuntimeError(label+': '+str(result.returncode)+': '+result.stderr[-1500:])
        return result
    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0
        return {k:subprocess.check_output(['git','rev-parse',ref],cwd=ROOT,text=True).strip()
                for k,ref in [('commit','HEAD'),('tree','HEAD^{tree}') ]}
    def emit(label,entry,strategy,library):
        path=out/(label+'.vive')
        run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',strategy,
                          '--core-library',library,'--lake',lake,'--output',path])
        run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path]);return path
    def reference(label,path,rows):
        return [json.loads(line) for line in run(label,[lake,'env','lean','--run',
            ROOT/'surface/tests/results/Reference.lean',path,'surface_export',
            *[','.join(map(str,row['inputs'])) for row in rows]]).stdout.splitlines()]
    def expected_reference(row):
        return dict(inputs=row['inputs'],ok=row['expected']['status']=='returned',
                    words=row['expected']['words'],fault=None)
    def native(label,path,flags):
        c=out/(label+'.c');binary=out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export',
                                         'vive_public','--trust-foreign-module',LIBRARY]).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,HERE/'observer.c','-o',binary]);return binary
    save()
    try:
        report['source_state_start']=state()
        run('core-source-identity',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        report['compiler']=run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        directory=out/'source';directory.mkdir()
        for name in ('entry.vive','bridge.vive'):shutil.copy(HERE/name,directory/name)
        shutil.copy(ROOT/'surface/tests/modules/resources/worker.vive',directory/'worker.vive')
        source=directory/'entry.vive';rows=cases();groups={}
        for row in rows:groups.setdefault(json.dumps(row['provider'],sort_keys=True),[]).append(row)
        providers=[]
        for index,group in enumerate(groups.values()):
            provider=out/('provider-'+str(index)+'.vive');provider.write_text(model.source(group[0]['provider']))
            providers.append((provider,group))
        for entry in ('run','forwarded'):
            for strategy in ('inline','shared'):
                label=entry+'-'+strategy;path=emit(label,entry,strategy,LIBRARY)
                for grant in (None,source):
                    name=label+('-no-grant' if grant is None else '-wrong-grant')
                    argv=[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_public']
                    if grant:argv+=['--trust-foreign-module',grant]
                    result=run(name,argv,1);assert not result.stdout and 'requires host trust' in result.stderr
                    report['grants'].append(dict(id=name,stdout_empty=True))
                observations=[]
                for index,(provider,group) in enumerate(providers):
                    modeled=emit(label+'-model-'+str(index),entry,strategy,provider)
                    actual=reference(label+'-reference-'+str(index),modeled,group)
                    assert actual==[expected_reference(row) for row in group],(label,index,actual)
                    observations += [dict(id=row['id'],observed=value) for row,value in zip(group,actual)]
                report['reference'][label]=observations;save()
                for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                        'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                    name=label+'-'+profile;binary=native(name,path,flags);observations=[]
                    for row in rows:
                        result=run(name+'-'+row['id'],[binary,*native_arguments(row)])
                        if profile=='sanitized':assert not result.stderr,'Sanitizer execution diagnostic'
                        actual=json.loads(result.stdout);assert actual==row['expected'],(name,row['id'],actual)
                        observations.append(dict(id=row['id'],observed=actual))
                    report['native'][name]=observations;save()
                case=next(row for row in rows if row['id']==CONTRACT['late_guard_control']['case'])
                name=label+'-late-guard';mutant=out/(name+'.vive');mutant.write_text(late_guard(path.read_text()))
                run(name+'-admit',[CORE/'.lake/build/bin/vive','check',mutant]);binary=native(name,mutant,['-O2'])
                actual=json.loads(run(name,[binary,*native_arguments(case)]).stdout)
                assert actual==CONTRACT['late_guard_control']['expected_wrong'] and actual!=case['expected']
                provider=out/(name+'-provider.vive');provider.write_text(model.source(case['provider']))
                modeled=emit(name+'-model',entry,strategy,provider);modeled.write_text(late_guard(modeled.read_text()))
                run(name+'-model-mutated-admit',[CORE/'.lake/build/bin/vive','check',modeled])
                ref=reference(name+'-reference',modeled,[case])[0]
                assert ref==expected_reference(case),'Reference does not observe physical effects'
                report['controls'].append(dict(id=name,admitted=True,native=actual,reference=ref,
                    reference_detected=False,native_detected=True));save()
                print(label,'passed',len(rows),'Reference /',len(rows)*3,'native',flush=True)
        report['source_state_end']=state();assert report['source_state_end']==report['source_state_start']
        report.update(status='passed',reference_count=sum(map(len,report['reference'].values())),
            native_count=sum(map(len,report['native'].values())),limits=[
                'Later finite holdouts; original public-input qualification and all historical expectations remain unchanged.',
                'Reference observes returned values/traps, not physical effects; native observer catches late-guard events.',
                'No new resource rule, arbitrary foreign-fault guarantee, cancellation, token or production-size result.'])
    except Exception as error:report.update(status='failed',error=str(error));raise
    finally:save()


if __name__=='__main__':main()
