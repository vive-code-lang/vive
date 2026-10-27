"""Measure a complete owned BinaryHeap lifecycle using stock PeekMut controls."""
import argparse
from functools import cache
import heapq
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0,str(CORE))
from bench.algorithms.measure import CLOCK, MASK, SIZES, invoke, measure, run


@cache
def digest(kind,n,mode):
    heap=[]
    for id in range(n):
        heapq.heappush(heap,(-(((id*13)^7)&15),-id))
    h=7

    def mix(x):
        nonlocal h
        h=(33*h+x)&MASK

    def observe(rank,id):
        for x in (rank,id,id,id^90):
            mix(x)

    for i in range(n if mode!=5 else 0):
        rank,id=(-v for v in heap[0])
        observe(rank,id)
        if mode==1 or mode==3 and i%2==0:
            heapq.heapreplace(heap,(-(i&3),-id))
        elif mode==2:
            heapq.heapreplace(heap,(-(rank+17+i),-id))
        elif mode in (3,4):
            heapq.heappop(heap)
    mix(len(heap))
    while heap:
        rank,id=(-v for v in heapq.heappop(heap))
        observe(rank,id)
    return h


def build(out):
    cc,rust=os.getenv('CC','clang'),os.getenv('RUSTC','rustc')
    flags=['-O3','-march=x86-64-v3','-std=c11']
    rustflags=['--edition=2021','--crate-type=staticlib','--cfg','vive_clock','-Copt-level=3',
               '-Cpanic=abort','-Ctarget-cpu=x86-64-v3']
    code=run(CORE/'.lake/build/bin/nativeC','export',HERE/'heap_edit.vive',
             'heap_edit_clock','vive_heap_edit').stdout
    unit=out/'heap_edit.c'
    unit.write_text(code)
    run(cc,*flags,'-DVIVE_OBSERVE=0','-I',CORE/'runtime','-c',unit,'-o',out/'heap_edit.o')
    run(rust,*rustflags,HERE/'stock.rs','-o',out/'stock.a')
    for app,symbol,obj in [('vive','vive_heap_edit','heap_edit.o'),('rust','run_heap_edit','stock.a')]:
        clock=out/(app+'-clock.o')
        run(cc,*flags,'-DKERNEL='+symbol,'-c',CLOCK/'driver.c','-o',clock)
        run(cc,clock,out/obj,'-pthread','-lm','-ldl','-o',out/('heap_edit-'+app))
    return dict(cc=run(cc,'--version').stdout.splitlines()[0],rustc=run(rust,'--version','--verbose').stdout,
                c_flags=flags,rust_flags=rustflags,source_revision=run('git','-C',CORE,'rev-parse','HEAD').stdout.strip())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cpu',type=int)
    args=p.parse_args()
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    env=build(out)
    for mode in range(6):
        for n in (0,4,*SIZES):
            if n<=4:
                ref=json.loads(run(CORE/'.lake/build/bin/nativeC','reference',HERE/'heap_edit.vive',
                                   'heap_edit_clock',str(n),str(mode)).stdout)
                assert ref==dict(status='ok',result=digest('heap_edit',n,mode))
            for app in ('vive','rust'):
                invoke(out,'heap_edit',n,mode,app,oracle=digest)
    if args.cpu is not None:
        env.update(cpu=args.cpu,blocks=24)
        measure(out,args.cpu,[('heap_edit',mode) for mode in range(6)],digest,apps=('vive','rust'))
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
    print('Six complete owning heap lifecycles agree with the independent priority queue and stock Rust.')


if __name__=='__main__':
    main()
