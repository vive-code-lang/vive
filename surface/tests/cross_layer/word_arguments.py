#!/usr/bin/env python3
"""Run the frozen argument-count/order/snapshot acceptance matrix."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from surface.tests.cross_layer.processes import run_process
HERE=ROOT/'surface/tests/libraries/multi-output/admission'
CORE=ROOT/'core'
factory=importlib.import_module('surface.tests.libraries.multi-output.admission.argument_sources')
observer=importlib.import_module('surface.tests.libraries.multi-output.admission.argument_observer')
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':[
    '-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
COMPATIBILITY=[
    ('args0-err-err','manual'),
    ('args1-err','lazy-shared-alias'),
    ('args7-ok','ordinary-inline-run'),
    ('args16-err','temporary-shared-ignore'),
    ('args64-ok','lazy-inline-run'),
    ('args64-err','lazy-shared-alias')]



def expected(case):
    return dict(inputs=case['inputs'],ok=not case.get('trap',False),words=case.get('words',[]),fault=None)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    args=parser.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    pin=git('rev-parse','HEAD');built=git('rev-parse',args.core_tools_built_from)
    guarded=['core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT)),
        str(Path(__file__).relative_to(ROOT)),'surface/tests/cross_layer/WordArgumentReference.lean',
        'surface/tests/cross_layer/processes.py']
    assert not git('status','--porcelain','--',*guarded)
    assert not git('diff',built,pin,'--','core')
    corpus=json.loads((HERE/'arguments.json').read_text())
    assert len(corpus['families'])==30
    data=dict(status='running',route='internal-word-argument-acceptance-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built,source_dirty=False,oracle_freeze='cc6a9b0a',normal_admission=False,
        reference_mode='prepared-entry-bytecode',reference_chunk_subjects=8,
        commands=[],providers=[],surface=[],subjects=[],runs=[],reference_observations=0,native_observations=0,
        normal_refusals=0,core_admissions=0,reference_compatibility_observations=0,
        scope='Finite argument-count/order/value-snapshot gate with exact host ABI dimensions. Source domains0..9 and0..20000. Internal acceptance only; no normal word/byte admission, native proof, performance or deployment claim.')


    def norm(value):
        return str(value).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')

    def append(name,row):
        # An interrupted process leaves a running checkpoint and append-only
        # receipts. It never turns a partial matrix into a successful report.
        with (out/(name+'.jsonl')).open('a') as stream:stream.write(json.dumps(row)+'\n')

    def progress(stage,label=''):
        temporary=out/'progress.tmp'
        summary={key:data[key] for key in ('status','source_revision','core_tools_built_from',
            'reference_observations','native_observations','normal_refusals','core_admissions')}
        summary.update(stage=stage,last_label=label,command_count=len(data['commands']),subjects=len(data['subjects']))
        temporary.write_text(json.dumps(summary,indent=2)+'\n');temporary.replace(out/'progress.json')

    def finish():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')

    def run(label,argv,*,cwd=ROOT,code=0,stdin=None,emission=False):
        try:
            result=run_process(argv,cwd=cwd,stdin=stdin,
                timeout=180,env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            row=dict(label=label,argv=[norm(a) for a in argv],outcome='timeout',
                partial_stdout=norm(error.stdout or ''),partial_stderr=norm(error.stderr or ''))
            data['commands'].append(row);append('commands',row);raise
        row=dict(label=label,argv=[norm(a) for a in argv],cwd=norm(cwd),exit_code=result.returncode,
            stderr=norm(result.stderr))
        if stdin is not None:row['stdin']=stdin
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        data['commands'].append(row);append('commands',row);progress('command',label)
        assert result.returncode==code,(label,result.stdout,result.stderr)
        assert not (result.stderr if code==0 else result.stdout),(label,'wrong output channel')
        return result.stdout if code==0 else result.stderr

    subjects=[]
    progress('starting')
    try:
        run('compiler-version',['clang-18','--version'])
        run('lean-version',[lake,'env','lean','--version'],cwd=CORE)
        for family in corpus['families']:
            directory=out/family['id'];directory.mkdir()
            provider=directory/'provider.vive';provider.write_text(factory.provider(family))
            source=directory/'source.vive';source.write_text(factory.source(family))
            run(family['id']+'-provider-check',[CORE/'.lake/build/bin/vive','check',provider]);data['core_admissions']+=1
            interface=directory/'interface.json'
            interface.write_text(run(family['id']+'-declarations',[CORE/'.lake/build/bin/declarations',provider]))
            data['providers'].append(dict(family=family['id'],program=provider.read_text(),interface=json.loads(interface.read_text())))
            common=['--core-library',provider,'--core-query','compiled','--lake',lake]
            for action in ('check','inline','shared'):
                products=[]
                if action=='check':argv=[ROOT/'surface/vive','check',source,*common]
                else:
                    product=directory/('normal-'+action+'.vive');mapping=product.with_suffix('.map.json');products=[product,mapping]
                    argv=[ROOT/'surface/vive','emit-core-export',source,'--entry','run','--calls',action,
                        '--output',product,'--map',mapping,*common]
                reply=json.loads(run(family['id']+'-normal-'+action,argv,code=2))
                assert reply['diagnostic']['code']=='S_LIBRARY' and all(not p.exists() for p in products)
                data['normal_refusals']+=1
            for storage in ('ordinary','temporary','lazy'):
                for calls in ('inline','shared'):
                    for entry in ('run','ignore','alias'):
                        name='-'.join((family['id'],storage,calls,entry));place=directory/('-'.join((storage,calls,entry)));place.mkdir()
                        program=place/'program.vive'
                        reply=json.loads(run(name+'-emit',[sys.executable,HERE.parent/'emit.py',source,
                            '--provider',provider,'--interface',interface,'--entry',entry,'--calls',calls,
                            '--storage',storage,'--output',program]))
                        assert reply['status']=='experimental-structured-word-emission' and reply['public_admission'] is False
                        assert reply['source']==source.read_text() and reply['inputs']==(1 if entry=='alias' and family['arity'] else family['arity'])
                        width=1 if entry=='ignore' else family['width']
                        assert reply['outputs']==width and reply['storage']==storage
                        assert reply['mappings']==json.loads(program.with_suffix('.map.json').read_text()) and reply['mappings']
                        receipt=dict(subject=name,family=family['id'],calls=calls,entry=entry,**reply)
                        data['surface'].append(receipt);append('surface',receipt)
                        cases=[c for c in family['cases'] if c['entry']==entry]
                        subjects.append(dict(subject=name,family=family['id'],storage=storage,calls=calls,
                            entry=entry,path=program,procedure='surface_export',width=width,inputs=reply['inputs'],cases=cases))
            place=directory/'manual';place.mkdir();program=place/'program.vive'
            program.write_text(factory.manual(family,'../provider.vive'))
            subjects.append(dict(subject=family['id']+'-manual',family=family['id'],storage='manual',calls='core',entry='run',
                path=program,procedure='observe',width=family['width'],inputs=family['arity'],cases=[c for c in family['cases'] if c['entry']=='run']))
        for subject in subjects:
            run(subject['subject']+'-check',[CORE/'.lake/build/bin/vive','check',subject['path']]);data['core_admissions']+=1
            receipt={**subject,'path':norm(subject['path']),'program':subject['path'].read_text(),'observer':observer.render(subject['inputs'],subject['width'])};data['subjects'].append(receipt);append('subjects',receipt)
        assert len(subjects)==570 and len(data['surface'])==540 and data['normal_refusals']==90 and data['core_admissions']==600
        progress('reference')
        requests=[dict(subject=s['subject'],path=str(s['path']),entry=s['procedure'],cases=[c['inputs'] for c in s['cases']]) for s in subjects]
        for offset in range(0,len(requests),8):
            chunk=requests[offset:offset+8]
            manifest=out/('reference-'+str(offset//8)+'.json')
            manifest.write_text(json.dumps(chunk,indent=2)+'\n')
            raw=run('reference-matrix-'+str(offset//8),[lake,'env','lean','--run',ROOT/'surface/tests/cross_layer/WordArgumentReference.lean',manifest],cwd=CORE)
            observed=[json.loads(line) for line in raw.splitlines()]
            selected=subjects[offset:offset+8]
            assert [r['subject'] for r in observed]==[subject['subject'] for subject in selected]
            for subject,row in zip(selected,observed):
                assert row['observed']==[expected(c) for c in subject['cases']],(subject['subject'],row)
                receipt=dict(receiver='reference',**row);data['runs'].append(receipt);append('runs',receipt)
                data['reference_observations']+=len(row['observed'])
            progress('reference','chunk-'+str(offset//8))
        assert data['reference_observations']==corpus['planned_reference_observations']==9124
        for family,suffix in COMPATIBILITY:
            name=family+'-'+suffix;subject=next(s for s in subjects if s['subject']==name)
            raw=run(name+'-reference-compatibility',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                subject['path'],subject['procedure'],*(','.join(map(str,c['inputs'])) if c['inputs'] else '-' for c in subject['cases'])],cwd=CORE)
            actual=[json.loads(line) for line in raw.splitlines()]
            assert actual==[expected(c) for c in subject['cases']]
            data['reference_compatibility_observations']+=len(actual)
        assert data['reference_compatibility_observations']>0
        progress('native')
        for index,subject in enumerate(subjects):
            name=subject['subject'];directory=subject['path'].parent;c=directory/'generated.c'
            c.write_text(run(name+'-export',[CORE/'.lake/build/bin/nativeC','export',subject['path'],subject['procedure'],'vive_arguments'],emission=True))
            caller=directory/'observer.c';caller.write_text(observer.render(subject['inputs'],subject['width']))
            tape=''.join(' '.join(map(str,c['inputs']))+'\n' for c in subject['cases'])
            for mode,flags in MODES.items():
                binary=directory/mode
                run(name+'-'+mode+'-build',['clang-18','-std=c11',*flags,
                    '-I',CORE/'runtime',c,caller,'-o',binary])
                raw=run(name+'-'+mode,[binary,'--batch'],stdin=tape)
                actual=[json.loads(line) for line in raw.splitlines()]
                assert actual==[expected(case) for case in subject['cases']],(name,mode,actual)
                receipt=dict(receiver='native',subject=name,mode=mode,observed=actual)
                data['runs'].append(receipt);append('runs',receipt)
                data['native_observations']+=len(actual);progress('native',name+'-'+mode)
            if (index+1)%50==0:print('Native programs:',index+1,'/570',flush=True)
        assert data['native_observations']==corpus['planned_native_observations']==27372 and len(data['runs'])==2280
        assert git('rev-parse','HEAD')==pin and not git('status','--porcelain','--',*guarded)
        data['status']='passed';finish();progress('complete')
        print('PASS:9124 Reference/27372 native argument acceptance observations;normal structured admission closed')
    except BaseException:
        data['status']='failed';finish();progress('failed');raise


if __name__=='__main__':main()
