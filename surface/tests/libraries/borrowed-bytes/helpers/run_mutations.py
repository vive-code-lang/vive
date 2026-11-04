#!/usr/bin/env python3
"""Require admitted,observed counterexamples;tool failures never count as detections."""
import argparse
from importlib import import_module
import json
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
evidence=import_module('surface.tests.libraries.borrowed-bytes.helpers.evidence')
CORE=ROOT/'core'
SYNTAX=HERE.parent/'syntax'


def require(condition,message):
    if not condition: raise RuntimeError(message)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--runtime',type=Path,required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    baseline=args.runtime.resolve();original=json.loads((baseline/'report.json').read_text())
    require(original['status']=='passed','runtime prerequisite failed')
    report=dict(status='running',runtime_source=original['source_revision'],source_revision=None,commands=[],controls=[])
    report['source_revision']=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    def norm(v):return str(v).replace(str(out),'$RUN_ROOT').replace(str(baseline),'$RUNTIME_ROOT').replace(str(ROOT),'$VIVE_ROOT')
    def unchanged():
        require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==report['source_revision'],
                'HEAD changed during mutation receiver')
        guarded=['core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT)),
                 str((SYNTAX/'position_observer.c').relative_to(ROOT)),
                 str((HERE.parent/'av1/Reference.lean').relative_to(ROOT))]
        require(not subprocess.check_output(['git','status','--porcelain','--',*guarded],cwd=ROOT,text=True),
                'guarded sources dirty')
    def save():
        p=out/'report.tmp';p.write_text(norm(json.dumps(report,indent=2))+'\n');p.replace(out/'report.json')
    def run(label,argv,cwd=ROOT):
        p=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180)
        report['commands'].append(dict(label=label,argv=list(map(norm,argv)),returncode=p.returncode,
                                       stdout=norm(p.stdout),stderr=norm(p.stderr)));save()
        require(p.returncode==0,label+': '+p.stderr[-1800:]);return p.stdout
    def observe(label,program,row,directory):
        path=directory/'inputs.json';path.write_text(json.dumps([dict(id=row['id'],bytes=list(bytes.fromhex(row['hex'])),inputs=row['inputs'])])+'\n')
        answer=json.loads(run(label+'-reference',[args.lake.resolve(),'env','lean','--run',HERE/'Observe.lean',program,'surface_export',path],CORE))
        require(len(answer)==1,'missing reference observation')
        actual=answer[0];require(actual['fault'] is None and actual['unchanged_memory'] and actual['allocations']==0,'unsafe/faulty observation is not a semantic witness')
        return dict(ok=actual['ok'],words=actual['words'])
    def native(label,program,row,directory,inputs,outputs,grant=None):
        command=[CORE/'.lake/build/bin/nativeC','export',program,'surface_export','vive_helper_entry']
        if grant:command+=['--trust-foreign-module',grant]
        generated=run(label+'-export',command)
        params='const uint8_t *data,size_t length,uint64_t first,uint64_t last,uint64_t mode,uint64_t *a'
        if outputs==2:params+=',uint64_t *b'
        actuals=['data','length',*['first','last','mode'][:inputs],'a',*(['b'] if outputs==2 else [])]
        text='#define _GNU_SOURCE\n'+generated+'\nbool vive_position('+params+') {return vive_helper_entry('+','.join(actuals)+');}\n'
        path=directory/'generated.c';path.write_text(text)
        binary=directory/'native.bin'
        run(label+'-compile',['clang-18','-std=c11','-O2','-DOUTPUT_WORDS='+str(outputs),'-I',CORE/'runtime',path,SYNTAX/'position_observer.c','-o',binary])
        scalars=[*row['inputs'],*([0]*(3-len(row['inputs'])))]
        return json.loads(run(label+'-native',[binary,row['hex'],*scalars,'right']))
    save()
    try:
        unchanged()
        evidence.validate_runtime(original)
        changes=subprocess.check_output(['git','diff','--name-only',original['source_revision'],'HEAD','--',
                                         'core','surface/compiler'],cwd=ROOT,text=True).splitlines()
        # Paired publication edits these two references after qualification. Keep
        # every actual compiler/Core input pinned while recording that exact delta.
        documentation={'core/spec/SPEC.md','core/spec/SPEC.html'}
        require(set(changes)<=documentation,'runtime/compiler sources differ')
        report['core_documentation_delta']=changes
        # Baseline products are ignored mutable files. Bind them to the passing receipt.
        for artifact in original['artifacts']:
            for receiver in ('native','reference'):
                path=baseline/artifact['subject']/(receiver+'.vive')
                recorded=path.read_text().replace(str(baseline),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')
                require(recorded==artifact['core_'+receiver], 'baseline Core differs from receipt: '+str(path))
        controls=json.loads((HERE/'runtime-controls.json').read_text())
        values=json.loads((HERE/'cases.json').read_text())['cases'];ordering=json.loads((HERE/'ordering.json').read_text())['cases']
        frozen_ordering=json.loads((HERE/'ordering.json').read_text())
        for receiver in ('native','reference'):
            require((baseline/(receiver+'-provider.vive')).read_text()==frozen_ordering[receiver+'_provider'],
                    'baseline ordering provider changed')
        for control in controls['core_mutations']:
            case=next(c for c in values if c['id']==control['case']);row=next(r for r in case['observations'] if r['id']==control['observation'])
            directory=out/control['id'];directory.mkdir()
            text=(baseline/(case['id']+'-inline')/'native.vive').read_text()
            if control['id']=='strip-helper-window':
                text,count=re.subn(r'(?m)^(\s*call \w+ )(\w+)\[[^\]]+\]',r'\1\2',text)
            else:text,count=re.subn(r'(?m)^(\s*le \w+ )15( else \w+)$',r'\g<1>65535\2',text)
            require(count==1,'review ambiguous/missing mutation site')
            path=directory/'mutant.vive';path.write_text(text)
            run(control['id']+'-admit',[CORE/'.lake/build/bin/vive','check',path])
            reference=observe(control['id'],path,row,directory)
            outputs=1 if case['id']=='ignored-payload-guard' else 2
            actual=native(control['id'],path,row,directory,len(row['inputs']),outputs)
            expected=dict(ok=row['ok'],words=row['words'])
            require(reference!=expected,'reference missed admitted mutant')
            require(actual!=expected|{'trace':row.get('trace',[])},'native missed admitted mutant')
            report['controls'].append(dict(id=control['id'],kind='admitted-Core-mutation',reference=reference,native=actual,expected=expected,detected=True));unchanged();save()
        control=controls['source_mutations'][0]
        case=next(c for c in ordering if c['id']==control['case']);row=next(r for r in case['observations'] if r['id']==control['observation'])
        directory=out/control['id'];directory.mkdir()
        before='return via(step(1),input[0..1],step(mode));'
        require(case['source'].count(before)==1,'source mutation anchor changed')
        source=directory/'mutant.surface.vive';source.write_text(case['source'].replace(before,'later:=step(mode);return via(step(1),input[0..1],later);'))
        programs={}
        for receiver in ('reference','native'):
            program=directory/(receiver+'.vive');programs[receiver]=program
            run(receiver+'-source-edit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,'--entry','run','--calls','inline',
                '--core-library',baseline/(receiver+'-provider.vive'),'--core-query','compiled','--lake',args.lake.resolve(),'--output',program])
            run(receiver+'-source-admit',[CORE/'.lake/build/bin/vive','check',program])
        reference=observe(control['id'],programs['reference'],row,directory)
        actual=native(control['id'],programs['native'],row,directory,3,2,baseline/'native-provider.vive')
        expected=dict(ok=row['ok'],words=row['words']);require(reference==expected,'trace-only control unexpectedly differs in Reference values')
        require(dict(ok=actual['ok'],words=actual['words'])==expected,
                'trace-only control unexpectedly differs in native values')
        require(actual['trace']==[2,1,9] and actual['trace']!=row['trace'],
                'native missed the exact ordering-only edit')
        report['controls'].append(dict(id=control['id'],kind='admitted-source-edit',reference_unchanged=True,native=actual,expected=expected|{'trace':row['trace']},detected=True))
        unchanged();report['status']='passed';save();print('PASS: two admitted Core mutants and one admitted trace-only Source edit')
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error,file=sys.stderr);return 1
    return 0


if __name__=='__main__':raise SystemExit(main())
