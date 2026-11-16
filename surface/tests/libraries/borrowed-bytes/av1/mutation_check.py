#!/usr/bin/env python3
"""Replay frozen correct and deliberately wrong byte translations through real tools."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
MODES=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.baseline').MODES
mutate=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.mutations').mutate


def manifest():
    frozen=json.loads((HERE/'mutations.json').read_text())['cases']
    windows={c['id']:c for c in json.loads((HERE/'header-cases.json').read_text())['windows']}
    cases=[]
    for row in frozen:
        case=dict(row)
        if row['provider']=='real':
            c=windows[row['case']]
            case.update(hex=c['hex'],inputs=[c['first'],c['end']],
                intended=dict(ok=not c.get('trap',False),words=c.get('words',[])))
        else:case['inputs']=[]
        assert case['intended']!=case['wrong']
        cases.append(case)
    return cases


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    core=ROOT/'core';lake=args.lake.absolute();native=core/'.lake/build/bin/nativeC'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='admitted-surface-byte-mutations-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built,source_dirty=False,normal_admission=False,oracle_freeze='65255482',
        mutation_freeze='4edda195',commands=[],surface=[],programs=[],runs=[],
        reference_observations=0,native_observations=0,admissions=0,
        scope='Six frozen byte mistakes and separate postimplementation invalid-kind holdout. Correct and altered actual Core/Reference/native execution; no normal byte, packet, proof, token or deployment claim.')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False):
        try:
            actual=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            data['commands'].append(dict(label=label,argv=[norm(s) for s in argv],outcome='timeout'));save();raise
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    def execute(label,program,entry,cases,wrong):
        directory=program.parent
        run(label+'-check',[core/'.lake/build/bin/vive','check',program]);data['admissions']+=1
        rows=[dict(bytes=list(bytes.fromhex(c['hex'])),inputs=c['inputs'],**c['wrong' if wrong else 'intended']) for c in cases]
        path=directory/'cases.json';path.write_text(json.dumps(rows))
        observed=json.loads(run(label+'-reference',[lake,'env','lean','--run',HERE/'Reference.lean',program,'surface_export',path],cwd=core))
        wanted=dict(cases=len(rows),accepted=sum(r['ok'] for r in rows),refused=sum(not r['ok'] for r in rows),
            unchanged_memory=len(rows),allocations=0)
        assert observed==wanted
        data['runs'].append(dict(subject=label,receiver='reference',wrong=wrong,cases=[c['id'] for c in cases],observed=observed))
        data['reference_observations']+=len(rows)
        generated=directory/'generated.c'
        generated.write_text(run(label+'-export',[native,'export',program,'surface_export','vive_mutant'],emission=True))
        for mode,flags in MODES.items():
            binary=directory/mode
            run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DINPUT_WORDS='+str(2 if entry=='window' else 0),
                '-DOUTPUT_WORDS='+str(4 if entry=='window' else 2),'-I',core/'runtime',generated,HERE/'mutation-observer.c','-o',binary])
            for placement in ('left','right'):
                for case,row in zip(cases,rows):
                    words=case['inputs'] or [0,0]
                    actual=json.loads(run(label+'-'+mode+'-'+placement+'-'+case['id'],[binary,case['hex'],*words,placement]))
                    intended=case['wrong' if wrong else 'intended']
                    assert actual==intended
                    data['runs'].append(dict(subject=label,receiver='native',wrong=wrong,mode=mode,placement=placement,
                        case=case['id'],observed=actual,detected=(actual!=case['intended']) if wrong else False))
                    data['native_observations']+=1
            save()
    save()
    try:
        cases=manifest()
        providers=dict(real=ROOT/'ports/ffmpeg/av1_obu/header.vive',**{'invalid-kind':HERE/'invalid-kind.vive'})
        interfaces={}
        for name,path in providers.items():
            interface=out/(name+'-interface.json')
            interface.write_text(run(name+'-declarations',[core/'.lake/build/bin/declarations',path]))
            interfaces[name]=interface
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for provider,entry in [('real','window'),('invalid-kind','ignore')]:
                    selected=[c for c in cases if c['provider']==provider]
                    label='correct-'+storage+'-'+strategy+'-'+provider
                    directory=out/label;directory.mkdir()
                    program=directory/'program.vive'
                    receipt=json.loads(run(label+'-emit',[sys.executable,HERE/'emit.py',HERE/'program.vive',
                        '--provider',providers[provider],'--interface',interfaces[provider],'--entry',entry,
                        '--storage',storage,'--calls',strategy,'--output',program]))
                    assert receipt['status']=='experimental-byte-view-emission' and receipt['normal_admission'] is False
                    assert receipt['source']==(HERE/'program.vive').read_text()
                    data['surface'].append(dict(subject=label,provider=provider,**receipt))
                    original=program.read_text()
                    execute(label,program,entry,selected,False)
                    for case in selected:
                        label='wrong-'+storage+'-'+strategy+'-'+case['id']
                        directory=out/label;directory.mkdir()
                        program=directory/'program.vive';changed=mutate(original,case['id']);program.write_text(changed)
                        data['programs'].append(dict(subject=label,provider=provider,mutation=case['id'],entry=entry,
                            storage=storage,calls=strategy,original_core=original,mutated_core=changed))
                        execute(label,program,entry,[case],True)
        assert data['reference_observations']==72 and data['native_observations']==432 and data['admissions']==48
        data['status']='passed';save();print('PASS:72 Reference/432 native correct/mutant observations;48 admitted programs')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
