"""Measure tagged BTreeSet construction, lazy algebra and ordered disposal."""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0,str(CORE))
from bench.algorithms.measure import CLOCK, SIZES, invoke, measure, run
from check import MAX, expected
from check_clone import expected as expected_clone


@cache
def digest(kind, n, mode):
    if kind=='clone_clock':
        scenario,op=divmod(mode,4)
        m,b,sb,limit=n,1,2,0
        if scenario==1:b,limit=0,n//2
        elif scenario==2:m,b,sb=(n+31)//32,2,64
        elif scenario==3:limit=2*n
        elif scenario>=4:op,b,limit=op+4,0,(0,1,8)[scenario-4]
        return expected_clone((n,m,0,b,2,sb,op,1,limit))
    scenario,variant=divmod(mode,5)
    op=4 if not variant else variant-1
    na,nb,a0,b0,sa,sb,limit=n,n,0,1,2,2,MAX
    if scenario==1:
        b0=0
    elif scenario==2:
        nb,b0,sb=(n+31)//32,2,64
    elif scenario==3:
        na,a0,sa,b0=(n+31)//32,2,64,0
    elif scenario==4:
        b0=2*n
    elif scenario==5:
        limit=8
    return expected((na,nb,a0,b0,sa,sb,op,1,limit))


def build(out,kind='set_algebra'):
    cc, rust = os.getenv('CC','clang'),os.getenv('RUSTC','rustc')
    flags=['-O3','-march=x86-64-v3','-std=c11']
    rustflags=['--edition=2021','--crate-type=staticlib','--cfg','vive_clock','-Copt-level=3',
               '-Cpanic=abort','-Ctarget-cpu=x86-64-v3']
    root='set_algebra_run' if kind=='set_algebra' else 'clone_clock'
    if kind=='clone_clock':rustflags+=['--cfg','vive_clone_clock']
    source=HERE/(kind+'.vive')
    code=run(CORE/'.lake/build/bin/nativeC','export',source,root,'vive_'+kind).stdout
    unit=out/(kind+'.c')
    unit.write_text(code)
    run(cc,*flags,'-DVIVE_OBSERVE=0','-I',CORE/'runtime','-c',unit,'-o',out/(kind+'.o'))
    run(rust,*rustflags,HERE/'stock.rs','-o',out/'stock.a')
    for app,symbol,obj in [('vive','vive_'+kind,kind+'.o'),('rust','run_'+kind,'stock.a')]:
        clock=out/(app+'-clock.o')
        run(cc,*flags,'-DKERNEL='+symbol,'-c',CLOCK/'driver.c','-o',clock)
        run(cc,clock,out/obj,'-pthread','-lm','-ldl','-o',out/(kind+'-'+app))
    return dict(cc=run(cc,'--version').stdout.splitlines()[0],rustc=run(rust,'--version','--verbose').stdout,
                c_flags=flags,rust_flags=rustflags,source_revision=run('git','-C',CORE,'rev-parse','HEAD').stdout.strip())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cpu',type=int,help='time on this physical core after checking all digests')
    p.add_argument('--target-ms',type=int,default=200)
    p.add_argument('--clone',action='store_true',help='measure independently cloned positions')
    args=p.parse_args()
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    kind,root,count=('clone_clock','clone_clock',28) if args.clone else ('set_algebra','set_algebra_run',30)
    env=build(out,kind)
    for mode in range(count):
        for n in (0,4,*SIZES):
            if n<=4:
                observed=json.loads(run(CORE/'.lake/build/bin/nativeC','reference',HERE/(kind+'.vive'),
                                        root,str(n),str(mode)).stdout)
                assert observed==dict(status='ok',result=digest(kind,n,mode))
            for app in ('vive','rust'):
                invoke(out,kind,n,mode,app,oracle=digest)
    if args.cpu is not None:
        env.update(cpu=args.cpu,target_ms=args.target_ms,blocks=24)
        measure(out,args.cpu,[(kind,mode) for mode in range(count)],digest,
                repeats=1,apps=('vive','rust'),target_ms=args.target_ms)
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
    print(f'Verified {count} {kind} scenarios against sorted tagged keys, Vive and Rust.')


if __name__=='__main__':
    main()
