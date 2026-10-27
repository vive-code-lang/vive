#!/usr/bin/env python3
"""Execute frozen inference contexts through Core, Reference and native output."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3];CORE=ROOT/'core'
sys.path.insert(0,str(ROOT/'surface/tests'))
from propagation.transport import caller


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('lake','cc','core-tools-built-from'):parser.add_argument('--'+name,required=True)
    for name in ('artifacts','report'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--isolated',action='store_true',help='run the later single-entry and assignment holdouts')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=Path(shutil.which(args.lake) or args.lake).absolute();cc=shutil.which(args.cc)
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus_root=HERE/'isolated' if args.isolated else HERE
    corpus=json.loads((corpus_root/'cases.json').read_text())
    report=dict(status='running',passed=False,freeze_commit='be58c27c' if args.isolated else '539f1778',core_tools_built_from=args.core_tools_built_from,observations=[],controls=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True);tmp=args.report.with_suffix('.tmp')
        tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(args.report)
    def run(label,argv,code=0):
        r=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(r.stdout);(out/(label+'.stderr')).write_text(r.stderr)
        if '-sanitized-' in label and not label.endswith(('-cc','-export')) and r.stderr:raise RuntimeError(f'{label}: sanitizer diagnostic: {r.stderr[-1800:]}')
        if r.returncode!=code:raise RuntimeError(f'{label}: exit {r.returncode}: {r.stderr[-1800:]}')
        return r.stdout if code==0 else r.stderr
    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0,'commit tracked source first'
        def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
        return dict(commit=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),tracked_clean=True)
    def emit(label,source,entry,strategy):
        path=out/(label+'.vive');run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',strategy,'--output',path])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def reference(label,path,selected):
        return [json.loads(line) for line in run(label,[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',path,'surface_export',*[c['inputs'][0] for c in selected]]).splitlines()]
    def native(label,path,width,flags):
        source=out/(label+'.c');adapter=out/(label+'-caller.c');binary=out/(label+'.bin')
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']))
        adapter.write_text(caller(1,width));run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',source,adapter,'-o',binary]);return binary
    save()
    try:
        report['source_state_start']=state();report['git_base']=report['source_state_start']['commit'];report['compiler']=run('cc-version',[cc,'--version']).splitlines()[0]
        for item in corpus['entries']:
            selected=[c for c in corpus['cases'] if c['source']==item['source'] and c['entry']==item['entry']]
            expected=[dict(inputs=c['inputs'],ok=c['expected']['status']=='returned',words=c['expected']['words'],fault=None) for c in selected]
            for strategy in ('inline','shared'):
                label=Path(item['source']).stem+'-'+strategy+'-'+item['entry'];path=emit(label,corpus_root/item['source'],item['entry'],strategy)
                modeled=reference(label+'-reference',path,selected);assert modeled==expected,(label,modeled,expected)
                observed={}
                for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                    name=label+'-'+profile;binary=native(name,path,item['width'],flags)
                    rows=[json.loads(run(name+'-'+c['id'],[binary,*c['inputs']])) for c in selected]
                    assert rows==expected,(name,rows,expected);observed[profile]=rows
                report['observations'].append(dict(source=item['source'],entry=item['entry'],strategy=strategy,ids=[c['id'] for c in selected],reference=modeled,native=observed));save()
        changed=out/'wrong-value';changed.mkdir()
        for path in HERE.glob('*.vive'):shutil.copy(path,changed/path.name)
        source=changed/'scalar.vive';text=source.read_text();assert text.count('Value(n) => { return n; }')==1
        source.write_text(text.replace('Value(n) => { return n; }','Value(n) => { return 0; }'))
        path=emit('wrong-value',source,'plus','shared');case=next(c for c in corpus['cases'] if c['id']=='scalar-plus-2')
        modeled=reference('wrong-value-reference',path,[case])[0];binary=native('wrong-value',path,1,['-O2']);observed=json.loads(run('wrong-value-observe',[binary,2]))
        wrong=dict(inputs=[2],ok=True,words=[0],fault=None);assert modeled==wrong and observed==wrong and observed['words']!=case['expected']['words']
        report['controls']=[dict(id='wrong-helper-value',admitted=True,detected=True,reference=modeled,native=observed)]
        source=changed/'bare.vive';source.write_text('module client; import shapes as s; pub run(n:s.N)->s.Box{saved:=Boxed(n);return saved;}')
        refused=json.loads(run('bare-constructor',[ROOT/'surface/vive','check',source],2))['diagnostic'];assert refused['code']=='S_INFERENCE';report['bare_constructor_refusal']=refused
        report['source_state_end']=state();assert report['source_state_start']==report['source_state_end']
        count=len(corpus['cases'])
        report.update(status='passed',passed=True,case_count=count,reference_count=2*count,native_count=6*count,
            limitations=['Finite definite-context repair evidence; no new syntax, Core instruction or ABI.',
                        'Unknown constructor arguments remain conservative; no universal inference or native-correctness claim.'])
        save();print(f'PASS:{2*count} Reference/{6*count} native, bare-constructor refusal and admitted wrong-value mutation');return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
