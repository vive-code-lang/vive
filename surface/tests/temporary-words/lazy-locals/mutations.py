#!/usr/bin/env python3
"""Definite assignment and aliased helper results need independent failure controls."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT/'surface/tests'))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from propagation.transport import caller


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();tools=ROOT/'core/.lake/build/bin'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,'HEAD','--','core'],cwd=ROOT,text=True)
    assert not subprocess.check_output(['git','status','--porcelain','--','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    report=dict(format='lazy-local-mutations-v1',status='running',source_revision=pin, storage_compiler_revision=LAST_PYTHON,core_tools_built_from=built,
                oracle_freeze='2a430402',commands=[],controls=[])
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def norm(s):return s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,code=0,emission=False):
        r=subprocess.run(list(map(str,argv)),cwd=ROOT/'core',text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(str(a)) for a in argv],exit_code=r.returncode,stderr=norm(r.stderr))
        row.update(dict(stdout_bytes=len(r.stdout.encode())) if emission else dict(stdout=norm(r.stdout)))
        report['commands'].append(row);save();assert r.returncode==code,(label,r.stdout,r.stderr)
        if code==0:assert not r.stderr
        return r.stdout
    try:
        provider=HERE.parent/'provider.vive';interface=out/'interface.json'
        interface.write_text(run('declarations',[tools/'declarations',provider]))
        for name,source,entry in [('alias',HERE/'alias.vive','reuse'),('assign',HERE/'program.vive','assign')]:
            run(name+'-emit',[sys.executable,HERE.parent/'emit.py',source,'--provider',provider,'--interface',interface,
                '--output',out/(name+'.vive'),'--entry',entry,'--calls','shared','--lazy-locals'])
            run(name+'-admit',[tools/'vive','check',out/(name+'.vive')])
        assign=(out/'assign.vive').read_text()
        call=re.search(r'^  call surface_fn_\d+ (\w+) (\w+) ->',assign,re.M);assert call
        output=call[2];init=f'  set {output} 0\n';assert assign.count(init)==1
        first=re.search(r'^  set v\d+ v\d+\n',assign,re.M);assert first
        for name,body in [('missing-helper-output',assign.replace(init,'',1)),('missing-first-definition',assign[:first.start()]+assign[first.end():])]:
            path=out/(name+'.vive');path.write_text(body)
            run(name+'-admit',[tools/'vive','check',path],code=1)
            assert 'not definitely live' in report['commands'][-1]['stderr']
            report['controls'].append(dict(mutation=name,admitted=False,detected=True));save()
        alias=(out/'alias.vive').read_text()
        call=re.search(r'^  call surface_fn_\d+ (\w+) (\w+) (\w+) (\w+) ->',alias,re.M);assert call
        a,b,x,y=call.groups();snapshots=f'  set {a} {x}\n  set {b} {y}\n';zeros=f'  set {x} 0\n  set {y} 0\n'
        assert alias.count(snapshots+zeros)==1
        wrong=alias.replace(snapshots+zeros,zeros+snapshots,1)
        cases=json.loads((HERE/'alias-cases.json').read_text())['cases'];inputs=[','.join(map(str,c['inputs'])) for c in cases]
        wanted=[dict(**{k:c[k] for k in ('inputs','ok','words')},fault=None) for c in cases]
        for name,source in [('baseline',alias),('early-output-zero',wrong)]:
            path=out/(name+'.vive');path.write_text(source);run(name+'-admit',[tools/'vive','check',path])
            observed=[json.loads(s) for s in run(name+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',path,'surface_export',*inputs]).splitlines()]
            assert len(observed)==len(wanted)
            differences=[i for i,(a,b) in enumerate(zip(observed,wanted)) if a!=b]
            assert differences==([] if name=='baseline' else [1,2,3]),(name,observed)
            c=out/(name+'.c');c.write_text(run(name+'-export',[tools/'nativeC','export',path,'surface_export','vive_outcome'],emission=True))
            host=out/(name+'-host.c');host.write_text(caller(2,2))
            for mode,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}.items():
                binary=out/(name+'-'+mode)
                run(name+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-I',ROOT/'core/runtime',c,host,'-o',binary])
                actual=[json.loads(s) for s in run(name+'-'+mode+'-run',[binary,*inputs]).splitlines()]
                assert actual==observed,(name,mode,actual,observed)
            report['controls'].append(dict(mutation=name,admitted=True,detected=name!='baseline',different_inputs=[cases[i]['inputs'] for i in differences]));save()
        report['status']='passed';save();print('PASS: two definite-assignment refusals and aliased-result wrong-code detection')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
