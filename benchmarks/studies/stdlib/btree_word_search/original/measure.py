"""Compare complete build/edit/probe/drop lifecycles and the original owning seek."""
import argparse
from bisect import bisect_left, bisect_right
from functools import cache
import itertools
import json
import math
import os
from pathlib import Path
import random
import statistics
import subprocess
import time

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
ARMS=('shared','cursor','rust','cpp')
CASES=[(n,order,8) for n in (64,4096,65536) for order in (0,1)]
CASES += [(n,0,0) for n in (64,4096,65536)]
MASK=2**64-1


@cache
def expected(n,order,passes):
    keys=[3*i if i+1<n else MASK for i in range(n) if i%3!=1]
    keys=sorted(keys+[3*i+1 for i in range(1,n,6)])
    h=7
    for sweep in range(passes):
        for i in range(n):
            rank=i+7*sweep
            if order:rank=rank*2654435761+109
            flags=i&3
            query=MASK if i&63==63 else 3*(rank&(n-1))+flags
            rev=bool(flags&2);strict=bool(flags&1)
            pos=(bisect_right if rev!=strict else bisect_left)(keys,query)-int(rev)
            h=h*33&MASK
            if 0<=pos<len(keys):
                key=keys[pos]
                h=(((h+key)*33+key)*33+(key^90))&MASK
    return h


def build(out,run):
    cc=os.getenv('CC','gcc-13');cxx=os.getenv('CXX','g++-13');rust=os.getenv('RUSTC','rustc')
    flags=['-std=c11','-O3','-march=x86-64-v3','-I',CORE/'runtime']
    (out/'shared.c').write_text(run([CORE/'.lake/build/bin/nativeC','export',HERE/'bounds.vive','bound_sweep','vive_bound_sweep']))
    for src in [HERE/'clock.c',out/'shared.c']:
        run([cc,*flags,'-c',src,'-o',out/(src.stem+'.o')])
    run([cxx,'-std=c++20','-O3','-march=x86-64-v3','-c',HERE/'controls.cpp','-o',out/'cpp.o'])
    run([rust,'--edition=2021','--crate-type=staticlib','-Copt-level=3','-Cpanic=abort','-Ctarget-cpu=x86-64-v3',
         HERE/'controls.rs','-o',out/'rust.a'])
    for arm,linker,unit in [('shared',cc,'shared.o'),('rust',cc,'rust.a'),('cpp',cxx,'cpp.o')]:
        run([linker,out/'clock.o',out/unit,'-pthread','-ldl','-lm','-o',out/arm])
    env={name:run([exe,'--version']).splitlines()[0] for name,exe in [('cc',cc),('cpp',cxx),('rust',rust)]}
    env.update(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(), cases=CASES,
               flags=list(map(str,flags)),scope='build plus deletions, replacement keys, queries and destruction')
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


def main(args):
    out=args.out.resolve()
    if args.cpu is None:out.mkdir()
    else:os.sched_setaffinity(0,{args.cpu})
    with (out/('build.jsonl' if args.cpu is None else 'time.jsonl')).open('x') as log:
        def run(argv,**meta):
            argv=list(map(str,argv));start=time.time_ns()
            child=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
            affinity=sorted(os.sched_getaffinity(child.pid));stdout,stderr=child.communicate()
            print(json.dumps(dict(argv=argv,pid=child.pid,affinity=affinity,start_ns=start,end_ns=time.time_ns(),
                                  status=child.returncode,stdout=stdout,stderr=stderr,**meta)),file=log,flush=True)
            if child.returncode:raise RuntimeError((argv,stdout,stderr))
            return stdout
        def sample(arm,case,reps,stage,block=None,pos=None):
            binary=out/('shared' if arm=='cursor' else arm)
            ns,h=map(int,run([binary,*case,reps,int(arm=='cursor')],arm=arm,case=case,
                reps=reps,stage=stage,block=block,position=pos).split())
            assert h==expected(*case)*reps&MASK,(arm,case,h,expected(*case),reps)
            return ns
        if args.cpu is None:
            build(out,run)
            for case in [*CASES,(0,0,1),(1,1,3),(16,0,2),(16,1,2)]:
                for arm in ARMS:sample(arm,case,1,'check')
            return
        counts={}
        for case in CASES:
            timing_arms=ARMS if case[2] else ('shared','rust','cpp')
            pilot=min(sample(a,case,1,'pilot',0) for a in timing_arms)
            probe=max(1,math.ceil(60e6/pilot))
            steady=min(sample(a,case,probe,'pilot',1) for a in reversed(timing_arms))
            counts[case]=max(1,math.ceil(225e6/pilot),math.ceil(225e6*probe/steady))
        rng=random.Random(7611)
        schedule=[]
        for case in CASES:
            if case[2]:
                orders=[tuple(ARMS[i] for i in row) for row in
                        ((0,1,3,2),(1,2,0,3),(2,3,1,0),(3,0,2,1))]*2
            else:orders=list(itertools.permutations(('shared','rust','cpp')))
            schedule.extend((case,b,order) for b,order in enumerate(orders))
        rng.shuffle(schedule)
        samples={}
        for case,b,order in schedule:
            for pos,arm in enumerate(order):
                samples[case,b,arm]=sample(arm,case,counts[case],'full',b,pos)
        with (out/'ratios.tsv').open('x') as dest:
            print('n\tmixed\tpasses\tcontrol\tshared_ns_per_lifecycle\tq25\tmedian\tq75',file=dest)
            for case in CASES:
                blocks=range(8 if case[2] else 6)
                ns=statistics.median(samples[case,b,'shared']/counts[case] for b in blocks)
                for arm in (ARMS[1:] if case[2] else ('rust','cpp')):
                    ratios=[samples[case,b,'shared']/samples[case,b,arm] for b in blocks]
                    quantiles=statistics.quantiles(ratios,n=4,method='inclusive')
                    print(*case,arm,f'{ns:.2f}',*[f'{x:.5f}' for x in quantiles],sep='\t',file=dest)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--cpu',type=int)
    main(p.parse_args())
