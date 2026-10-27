"""Compare full tree construction, recovered-key visits and ordered drains."""
from functools import cache
import argparse
import json
import os
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0,str(CORE))
from bench.algorithms.measure import CLOCK, SIZES, invoke, measure, run
from recover_check import history


@cache
def digest(kind,n,mode):
    scenario,shape=divmod(mode,2)
    q,step=(109,2654435761) if shape else (0,1)
    queries=[]
    if scenario:
        for i in range(n):
            key=q&(n-1)
            if scenario==2 or (scenario==3 and i%2):key+=n
            queries.append((key,1))
            q+=step
    return history(n,queries)[0]


def build(out):
    cc,rust=os.getenv('CC','clang'),os.getenv('RUSTC','rustc')
    flags=['-O3','-march=x86-64-v3','-std=c11']
    rf=['--edition=2021','--crate-type=staticlib','--cfg','vive_clock','-Copt-level=3',
        '-Cpanic=abort','-Ctarget-cpu=x86-64-v3']
    code=run(CORE/'.lake/build/bin/nativeC','export',HERE/'keys.vive',
             'recovered_many','vive_entry_recovery').stdout
    unit=out/'entry_recovery.c';unit.write_text(code)
    run(cc,*flags,'-DVIVE_OBSERVE=0','-I',CORE/'runtime','-c',unit,'-o',out/'entry_recovery.o')
    run(rust,*rf,HERE/'stock.rs','-o',out/'stock.a')
    for arm,symbol,obj in [('vive','vive_entry_recovery','entry_recovery.o'),
                            ('recover','run_entry_recover','stock.a'),('entry','run_stock_entry','stock.a')]:
        clock=out/(arm+'-clock.o')
        run(cc,*flags,'-DKERNEL='+symbol,'-c',CLOCK/'driver.c','-o',clock)
        run(cc,clock,out/obj,'-pthread','-lm','-ldl','-o',out/('entry_recovery-'+arm))
    return dict(cc=run(cc,'--version').stdout.splitlines()[0],rustc=run(rust,'--version','--verbose').stdout,
                c_flags=flags,rust_flags=rf,source_revision=run('git','-C',CORE,'rev-parse','HEAD').stdout.strip())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cpu',type=int,help='time complete workloads on the selected CPU')
    args=p.parse_args()
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    env=build(out)
    for n in (0,4,*SIZES):
        for mode in range(8):
            if n<=4:
                ref=json.loads(run(CORE/'.lake/build/bin/nativeC','reference',HERE/'keys.vive',
                                   'recovered_many',str(n),str(mode)).stdout)
                assert ref==dict(status='ok',result=digest('entry_recovery',n,mode))
            for arm in ('vive','recover','entry'):
                invoke(out,'entry_recovery',n,mode,arm,oracle=digest)
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
    print('All eight complete entry workloads agree with the sorted model and both stock Rust controls.')
    if args.cpu is not None:
        measure(out,args.cpu,modes=[('entry_recovery',m) for m in range(8)],
                oracle=digest,repeats=1,apps=('vive','recover','entry'),target_ms=170)


if __name__=='__main__':
    main()
