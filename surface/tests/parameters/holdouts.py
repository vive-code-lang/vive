#!/usr/bin/env python3
"""Later outcome-argument holdouts and the separate standalone System route."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]; CORE=ROOT/'core'
sys.path.insert(0,str(HERE.parent))
from integration import execute_core
from propagation.transport import caller

SOURCE = """module later;
domain N=0..3;
sum Flag { Yes, No }
sum Wide { Empty, Pair(N,N) }
pass(value:Result[N,N])->Result[N,N] { n:=value?; return Ok(n); }
second(a:Result[N,N],b:Result[N,N])->Result[N,N] { a=Err(3); return b; }
mixed(a:N,b:Flag,c:Result[N,N],d:Wide,e:N)->Result[N,N] {
  match b { No=>{return Err(e);} Yes=>{} }
  match d { Empty=>{return c;} Pair(x,y)=>{return Ok(a+x+y+e);} }
}
pub propagate(fail:Bool,n:N)->Result[N,N] {
  value:Result[N,N]:=Ok(n);
  if fail { value=Err(n); }
  copied:=pass(value);
  match copied { Ok(x)=>{return Err(x);} Err(e)=>{return Ok(e);} }
}
pub alias(n:N)->Result[N,N] { value:Result[N,N]:=Ok(n);return second(value,value); }
pub widths(fail:Bool,n:N)->Result[N,N] {
  if fail { return mixed(0,No(),Err(n),Empty(),n); }
  return mixed(1,Yes(),Err(0),Pair(n,0),1);
}
"""
# Literal expectations exercise helper-local propagation, duplicate actuals,
# mixed tag/payload widths and the first overflowing scalar payload.
CASES = [
 ('propagate',[False,0],[1,0]),('propagate',[True,0],[0,0]),
 ('propagate',[False,3],[1,3]),('propagate',[True,3],[0,3]),
 ('alias',[0],[0,0]),('alias',[3],[0,3]),
 ('widths',[True,0],[1,0]),('widths',[True,3],[1,3]),
 ('widths',[False,0],[0,2]),('widths',[False,1],[0,3]),
 ('widths',[False,2],None),('widths',[False,3],None),
]
SYSTEM = [
 ('project',[0,3,3],{'status':'ok','value':0}),
 ('project',[1,3,3],{'status':'ok','value':3}),
 ('project',[2,1,2],{'status':'ok','value':3}),
 ('project',[2,2,2],{'status':'trap'}),
 ('flip',[False],{'status':'ok','value':True}),
 ('flip',[True],{'status':'ok','value':False}),
]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',passed=False,scope='postimplementation-holdouts',runs=[],standalone=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode:raise RuntimeError(f'{label}: {p.returncode}: {p.stderr[-1600:]}')
        return p.stdout
    save()
    try:
        report.update(git_base=run('git',['git','rev-parse','HEAD']).strip(),compiler=run('cc',[cc,'--version']).splitlines()[0])
        source=out/'later.surface.vive';source.write_text(SOURCE)
        for strategy in ('inline','shared'):
            for entry in ('propagate','alias','widths'):
                label=strategy+'-'+entry;path=out/(label+'.vive')
                selected=[c for c in CASES if c[0]==entry]
                arguments=[','.join(str(int(v)) for v in c[1]) for c in selected]
                expected=[dict(inputs=list(map(int,c[1])),ok=c[2] is not None,words=c[2] or [],fault=None) for c in selected]
                run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',strategy,'--output',path])
                run(label+'-check',[CORE/'.lake/build/bin/vive','check',path])
                observed=[json.loads(line) for line in run(label+'-ref',[lake,'env','lean','--run',HERE.parent/'results/Reference.lean',path,'surface_export',*arguments]).splitlines()]
                assert observed==expected,(label,'reference',observed,expected)
                c=out/(label+'.c');adapter=out/(label+'-caller.c')
                c.write_text(run(label+'-C',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']))
                adapter.write_text(caller(len(selected[0][1]),2))
                observations={'reference':observed}
                for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                    binary=out/(label+'-'+profile)
                    run(label+'-'+profile+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,adapter,'-o',binary])
                    observed=[json.loads(line) for line in run(label+'-'+profile,[binary,*arguments]).splitlines()]
                    assert observed==expected,(label,profile,observed,expected)
                    observations[profile]=observed
                report['runs'].append(dict(strategy=strategy,entry=entry,observed=observations));save()
        bins={name:CORE/'.lake/build/bin'/name for name in ('vive','nativeC')}
        for i,(entry,inputs,expected) in enumerate(SYSTEM):
            directory=out/f'system-{i}';directory.mkdir();path=directory/'program.vive'
            run(f'system-{i}',[ROOT/'surface/vive','emit-core',HERE/'program.vive','--entry',entry,'--inputs',json.dumps(inputs),'--output',path])
            observed,_,_=execute_core(path,directory,cc,bins,is_bool=entry=='flip')
            assert all(value==expected for value in observed.values()),(entry,inputs,observed,expected)
            report['standalone'].append(dict(entry=entry,inputs=inputs,expected=expected,observed=observed));save()
        report.update(status='passed',passed=True,limitations=['Finite later holdouts, not a new preimplementation freeze or general correctness proof.','Standalone System and callable typed-storage remain separate admitted profiles.'])
        save();print('PASS: 24 reference/72 native callable holdouts; six standalone clients');return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1

if __name__=='__main__':raise SystemExit(main())
