"""Compare repeated clear/refill of ordered maps and sets with stock Rust."""
import argparse
from functools import cache
from itertools import product
import json
import os
from pathlib import Path
import sys

from check import CORE, HERE, MASK, keys

sys.path.insert(0, str(CORE))
from bench.algorithms.measure import CLOCK, SIZES, invoke, run
from sample_clear import LAYOUTS, measure

KINDS = ('map_clear','set_clear')
MODES = (*range(6), *range(8,14), *range(16,22))


@cache
def digest(kind,n,mode):
    case=mode%8
    size=len(keys(n,int(case==4)))
    rounds=(0,1,1,4,2,4)[case]
    refill=0 if case==1 else n//16 if case==5 else n
    h=(7*33+size)&MASK
    for _ in range(rounds):
        h=(h*33+refill)&MASK
    return h


def build(out):
    cc,rust=os.getenv('CC','clang'),os.getenv('RUSTC','rustc')
    cflags=['-O3','-std=c11','-march=x86-64-v3']
    rflags=['--edition=2021','--crate-type=staticlib','-Copt-level=3','-Cpanic=abort','-Ctarget-cpu=x86-64-v3']
    run(rust,*rflags,HERE/'clear_clock.rs','-o',out/'stock.a')
    for kind in KINDS:
        unit=out/(kind+'.c')
        unit.write_text(run(CORE/'.lake/build/bin/nativeC','export',HERE/'clear_clock.vive',kind+'_run','vive_'+kind).stdout)
        run(cc,*cflags,'-DVIVE_OBSERVE=0','-I',CORE/'runtime','-c',unit,'-o',out/(kind+'.o'))
        for arm,symbol,obj in [('vive','vive_'+kind,kind+'.o'),('rust','run_'+kind,'stock.a')]:
            driver=out/(kind+'-'+arm+'-driver.o')
            run(cc,*cflags,'-DKERNEL='+symbol,'-c',CLOCK/'driver.c','-o',driver)
            for layout, objects in zip(LAYOUTS, ((driver, out/obj), (out/obj, driver)), strict=True):
                run(cc, '-Wl,-u,'+symbol, *objects, '-pthread', '-lm', '-ldl',
                    '-o', out/f'{kind}-{arm}-{layout}')
    return dict(source=run('git','-C',CORE,'rev-parse','HEAD').stdout.strip(),
                cc=run(cc,'--version').stdout.splitlines()[0],rustc=run(rust,'--version','--verbose').stdout,
                cflags=cflags,rustflags=rflags)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--target-ms',type=int,default=175)
    args=parser.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    environment=build(out)
    cohorts=[(k,m) for k in KINDS for m in MODES]
    for kind,mode in cohorts:
        for n in (0,4,17,*SIZES):
            if n<=17:
                result=json.loads(run(CORE/'.lake/build/bin/nativeC','reference',HERE/'clear_clock.vive',
                                      kind+'_run',str(n),str(mode),'--fuel','9000000').stdout)
                assert result=={'status':'ok','result':digest(kind,n,mode)}
            for arm in ('vive','rust'):
                for layout in LAYOUTS:
                    invoke(out, kind, n, mode, arm+'-'+layout, oracle=digest)
    if args.cpu is not None:
        environment.update(cpu=args.cpu,blocks=8,target_ms=args.target_ms)
        measure(out, args.cpu, list(product(KINDS, SIZES, range(6), LAYOUTS)), digest, args.target_ms)
    (out/'environment.json').write_text(json.dumps(environment,indent=2)+'\n')
    print('Verified 180 native/Rust clear, reuse and fresh lifecycles, 108 Reference')


if __name__=='__main__':
    main()
