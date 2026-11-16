#!/usr/bin/env python3
"""Deliberately break call-local output lowering against frozen literal histories."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from propagation.transport import caller


def mutations(source):
    match=re.search(r'  call rewrite (\w+) (\w+) (\w+) -> (\w+) (\w+)\n',source)
    assert match, 'fixture must exercise the consuming provider'
    incoming,_,temporary,ok,err=match.groups()
    blocks={}
    for label in (ok,err):
        body=re.search(r'^'+label+r':\n(.*?)(?=^\w+:)',source,re.M|re.S)
        assert body
        snapshot=re.match(r'  set (\w+) '+temporary+r'\n',body[1]);assert snapshot
        destination=snapshot[1]
        restore=f'  set {incoming} 0\n';drop=f'  drop {temporary}\n'
        guard=re.search(r'  le '+destination+r' 31 else \w+\n',body[1]);assert guard
        assert body[1].count(restore)==body[1].count(drop)==1
        blocks[label]=(body[1],snapshot[0],restore,drop,guard[0])
    def change(kind):
        text=source
        for body,snapshot,restore,drop,guard in blocks.values():
            if kind=='missing-snapshot':replacement=body.replace(snapshot,'',1)
            elif kind=='missing-drop':replacement=body.replace(drop,'',1)
            elif kind=='missing-restore':replacement=body.replace(restore,'',1)
            elif kind=='missing-guard':replacement=body.replace(guard,'',1)
            elif kind=='early-guard':replacement=body.replace(guard,'',1).replace(drop,guard+drop,1)
            else:raise AssertionError(kind)
            assert text.count(body)==1
            text=text.replace(body,replacement,1)
        assert text!=source
        return text
    return {kind:change(kind) for kind in ('missing-snapshot','missing-drop','missing-restore','missing-guard','early-guard')}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',required=True,type=Path)
    p.add_argument('--lake',required=True,type=Path)
    p.add_argument('--core-tools-built-from',required=True)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();tools=ROOT/'core/.lake/build/bin'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    core_pin=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',core_pin,'HEAD','--','core'],cwd=ROOT,text=True)
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    report=dict(format='temporary-word-mutations-v1',status='running',source_revision=pin, storage_compiler_revision=LAST_PYTHON,core_tools_built_from=core_pin,
                oracle_freeze='e80a1b94',commands=[],controls=[])
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def norm(s):return s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,code=0,emission=False):
        result=subprocess.run(list(map(str,argv)),cwd=ROOT/'core',text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(str(x)) for x in argv],exit_code=result.returncode,stderr=norm(result.stderr))
        row.update(dict(stdout_bytes=len(result.stdout.encode())) if emission else dict(stdout=norm(result.stdout)))
        report['commands'].append(row);save()
        assert result.returncode==code,(label,result.stdout,result.stderr)
        if code==0:assert not result.stderr,(label,result.stderr)
        return result.stdout
    try:
        cases=[c for c in json.loads((HERE/'cases.json').read_text())['cases'] if c['entry']=='choose']
        assert len(cases)==6
        inputs=[','.join(map(str,c['inputs'])) for c in cases]
        wanted=[{k:c[k] for k in ('inputs','ok','words','fault')} for c in cases]
        native_wanted=[dict(row,fault=None) for row in wanted]
        provider=HERE/'provider.vive';interface=out/'interface.json'
        interface.write_text(run('declarations',[tools/'declarations',provider]))
        for strategy in ('inline','shared'):
            directory=out/strategy;directory.mkdir();source=directory/'baseline.vive'
            run(strategy+'-emit',[sys.executable,HERE/'emit.py',HERE/'program.vive','--provider',provider,
                '--interface',interface,'--entry','choose','--calls',strategy,'--output',source])
            loop=directory/'repeat.vive'
            run(strategy+'-repeat-emit',[sys.executable,HERE/'emit.py',HERE/'program.vive','--provider',provider,
                '--interface',interface,'--entry','repeat','--calls',strategy,'--output',loop])
            variants={'baseline':source.read_text(),**mutations(source.read_text())}
            # An unused scalar may remain live at return. The drop is required
            # on a back edge because the next provider call needs a vacant output.
            variants['missing-drop']=mutations(loop.read_text())['missing-drop']
            for name,text in variants.items():
                label=strategy+'-'+name;path=directory/(name+'.vive');path.write_text(text)
                refused=name in ('missing-drop','missing-restore')
                run(label+'-admit',[tools/'vive','check',path],code=1 if refused else 0)
                if refused:
                    diagnostic=report['commands'][-1]['stderr']
                    assert diagnostic and any(word in diagnostic.lower() for word in ('occupancy','live','vacant')),diagnostic
                    report['controls'].append(dict(strategy=strategy,mutation=name,admitted=False,detected=True));save();continue
                rows=[json.loads(line) for line in run(label+'-reference',[lake,'env','lean','--run',
                    HERE.parent/'results/Reference.lean',path,'surface_export',*inputs]).splitlines()]
                actual=[dict(**{k:r[k] for k in ('inputs','ok','words')},fault=r['fault'] is not None) for r in rows]
                assert len(actual)==len(wanted)
                differences=[i for i,(a,b) in enumerate(zip(actual,wanted)) if a!=b]
                wrong=name in ('missing-snapshot','missing-guard')
                assert bool(differences)==wrong,(label,actual,wanted)
                c=directory/(name+'.c');c.write_text(run(label+'-export',[tools/'nativeC','export',path,'surface_export','vive_outcome'],emission=True))
                host=directory/(name+'-host.c');host.write_text(caller(3,2))
                for mode,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}.items():
                    binary=directory/(name+'-'+mode)
                    run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-I',ROOT/'core/runtime',c,host,'-o',binary])
                    native=[json.loads(line) for line in run(label+'-'+mode+'-run',[binary,*inputs]).splitlines()]
                    assert len(native)==len(native_wanted)
                    assert [i for i,(a,b) in enumerate(zip(native,native_wanted)) if a!=b]==differences
                report['controls'].append(dict(strategy=strategy,mutation=name,admitted=True,
                    detected=wrong,equivalent_control=not wrong,different_cases=[cases[i]['inputs'] for i in differences]))
                save()
        assert len(report['controls'])==12
        report.update(status='passed',scope='Test-only post-emission mutations; literal expectations remain frozen. Finite evidence, not native refinement.')
        save();print('PASS: both strategies reject two custody mutations, detect two wrong-code mutations and preserve the early-guard boundary control')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
