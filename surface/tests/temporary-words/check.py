#!/usr/bin/env python3
"""Frozen loop/branch histories through Core admission, Reference and native C."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON, compiler_snapshot
from propagation.transport import caller


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',required=True,type=Path)
    p.add_argument('--lake',required=True,type=Path)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--emitter',choices=('baseline','temporary','lazy','terminal'),default='baseline')
    p.add_argument('--suite',choices=('loops','consumed-ok','consumed-err','consumed-both','singletons','lazy-locals','result-alias'),default='loops')
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert pin==subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    lake=args.lake.absolute();tools=ROOT/'core/.lake/build/bin'
    report=dict(suite=args.suite,status='running',source_revision=pin, storage_compiler_revision=LAST_PYTHON,core_tools_built_from=pin,working_changes=[],emitter=args.emitter,
                oracle_freeze='e80a1b94',commands=[],runs=[],reference_observations=0,native_observations=0)
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def norm(text):return text.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,emission=False):
        result=subprocess.run(list(map(str,argv)),cwd=ROOT/'core',text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(str(a)) for a in argv],exit_code=result.returncode,stderr=norm(result.stderr))
        row.update(dict(stdout_bytes=len(result.stdout.encode())) if emission else dict(stdout=norm(result.stdout)))
        report['commands'].append(row);save();assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    try:
        source_program=HERE/'program.vive'
        case_file=HERE/'cases.json';provider=HERE/'provider.vive';count=25
        if args.suite=='result-alias':
            source_program=HERE/'lazy-locals/alias.vive'
            case_file=source_program.with_name('alias-cases.json');count=6
            report['oracle_freeze']='2a430402'
        elif args.suite=='lazy-locals':
            source_program=HERE/'lazy-locals/program.vive'
            case_file=source_program.with_name('cases.json');count=15
            report['oracle_freeze']='436628b4'
        elif args.suite.startswith('consumed-'):
            source_program=HERE.parent/'libraries/writeback/program.vive'
            case_file=source_program.with_name('cases.json');count=32
            provider=HERE.parent/'libraries/consumed-words'/(args.suite.removeprefix('consumed-')+'.vive')
            report['oracle_freeze']='a1f42e43'
        elif args.suite=='singletons':
            source_program=HERE.parent/'libraries/singletons/program.vive'
            case_file=source_program.with_name('cases.json');count=12
            provider=source_program.with_name('library.vive')
            report['oracle_freeze']='retained-preimplementation-singleton-corpus'
        corpus=json.loads(case_file.read_text());assert len(corpus['cases'])==count
        report['oracle_path']=str(case_file.relative_to(ROOT))
        if args.suite not in ('loops','lazy-locals','result-alias'):
            corpus['cases']=[dict(entry=c['entry'],inputs=c['inputs'],ok=c['expected']['status']=='returned',
                words=c['expected'].get('words',[]),fault=False) for c in corpus['cases']]
        if args.suite=='singletons':
            corpus['dimensions']={entry:(1,2) for entry in ('none','finish','success_only','repeat')}

        run('provider-check',[tools/'vive','check',provider])
        interface=out/'provider.json';interface.write_text(run('declarations',[tools/'declarations',provider]))
        run('clang-version',['clang-18','--version'])
        with compiler_snapshot(HERE / 'emit.py', LAST_PYTHON) as emitter:
            for strategy in ('inline','shared'):
                for entry,(arity,width) in corpus['dimensions'].items():
                    label=strategy+'-'+entry;directory=out/label;directory.mkdir();source=directory/'emitted.vive'
                    selected=[c for c in corpus['cases'] if c['entry']==entry]
                    if args.emitter=='baseline':
                        run(label+'-emit',[sys.executable, '-E', emitter.parents[2]/'vive', 'emit-core-export',source_program,'--entry',entry,
                            '--calls',strategy,'--output',source,'--core-library',provider,'--core-query','compiled','--lake',lake])
                    else:
                        run(label+'-emit',[sys.executable, '-E', emitter, source_program,'--entry',entry,'--calls',strategy,
                            '--output',source,'--provider',provider,'--interface',interface,
                            *(['--lazy-locals'] if args.emitter=='lazy' else ['--omit-scratch-drops'] if args.emitter=='terminal' else [])])
                    run(label+'-admit',[tools/'vive','check',source])
                    inputs=[','.join(map(str,c['inputs'])) for c in selected]
                    rows=[json.loads(line) for line in run(label+'-reference',[lake,'env','lean','--run',HERE.parent/'results/Reference.lean',source,'surface_export',*inputs]).splitlines()]
                    actual=[dict(**{k:r[k] for k in ('inputs','ok','words')},fault=r['fault'] is not None) for r in rows]
                    wanted=[{k:c[k] for k in ('inputs','ok','words','fault')} for c in selected]
                    assert actual==wanted,(label,actual,wanted);report['reference_observations']+=len(rows)
                    c=directory/'generated.c';c.write_text(run(label+'-export',[tools/'nativeC','export',source,'surface_export','vive_outcome'],emission=True))
                    host=directory/'host.c';host.write_text(caller(arity,width));sizes={}
                    for mode,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}.items():
                        binary=directory/mode
                        run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-I',ROOT/'core/runtime',c,host,'-o',binary])
                        actual=[json.loads(line) for line in run(label+'-'+mode+'-run',[binary,*inputs]).splitlines()]
                        assert actual==[{**row,'fault':None} for row in wanted],(label,mode,actual,wanted)
                        report['native_observations']+=len(actual)
                        sections=run(label+'-'+mode+'-size',['size','-A',binary])
                        sizes[mode]=dict(file_bytes=binary.stat().st_size,text_bytes=next(int(s.split()[1]) for s in sections.splitlines() if s.startswith('.text ')))
                    report['runs'].append(dict(entry=entry,strategy=strategy,core_bytes=source.stat().st_size,c_bytes=c.stat().st_size,sizes=sizes))
                    save()
        assert report['reference_observations']==count*2 and report['native_observations']==count*6
        report['status']='passed';save();print(f'PASS {args.suite}: {count*2} Reference and {count*6} native observations')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
