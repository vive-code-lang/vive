"""Build and time whole shared-iteration lifecycles in one native/Rust executable."""
import argparse

import compare
from functools import cache
import itertools
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE/'bench'))
from process_journal import logged
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

MASK = (1 << 64) - 1
FAMILIES = ('deque', 'map', 'set')
ARMS = ('typed', 'raw', 'rust')
CASES = list(itertools.product(FAMILIES, (64,4096,65536), (0,1), (0,1,16)))


@cache
def expected(family, n, mode, passes):
    keys = [(i*2654435761+109)&MASK for i in range(n)]
    if family=='deque':
        if mode:
            cut=n//4
            keys=keys[cut:]+keys[:cut]
            order=[keys[i//2] if i%2==0 else keys[-1-i//2] for i in range(n)]
        else:
            order=keys
        h=7
        for _ in range(passes):
            for i,word in enumerate(order):
                h=(h*33+word+n-i-1)&MASK
        return h
    if mode:
        keys=keys[::4]
    decrement=len(keys)*(len(keys)-1)//2
    values=sum(k*33+(k^90) for k in keys) if family=='map' else sum(keys)
    return (7+passes*(values+decrement))&MASK


def main(a):
    out=a.out.resolve()
    if a.cpu is None or a.confirm_from:
        out.mkdir(parents=True)
    if a.cpu is not None:
        os.sched_setaffinity(0,{a.cpu})
    old_study=a.confirm_from or out
    env={} if a.cpu is None else json.loads((old_study/'environment.json').read_text())
    comparison=bool(a.before_core or env.get('before_source'))
    cpp_map=bool(a.cpp_map or env.get('cpp_map'))
    families=('map',) if cpp_map else compare.FAMILIES if comparison else FAMILIES
    cases=[c for c in CASES if c[0] in families]
    arms=(*compare.ARMS,'cpp') if cpp_map else compare.ARMS if comparison else ARMS
    journal='build.jsonl' if a.cpu is None else 'time.jsonl'
    with (out/journal).open('x') as log:
        def command(argv, **tags):
            return logged(log,argv,**tags)
        def sample(case,arm,reps,stage,block=None,position=None):
            family,n,mode,passes=case
            selection,layout=compare.arguments(arm,mode)
            result=command([old_study/'clock',family,selection,str(n),str(layout),str(passes),str(reps)],
                           case=case,arm=arm,reps=reps,stage=stage,block=block,position=position)
            ns,digest=map(int,result.split())
            assert digest==expected(*case)*reps&MASK,(case,arm,reps,digest,expected(*case))
            return ns
        if a.cpu is None:
            objects=compare.build(command,a,out,CORE,HERE) if comparison else []
            for family in (() if comparison else FAMILIES):
                unit=out/(family+'.c')
                obj=unit.with_suffix('.o')
                unit.write_text(command([a.native,'export',HERE/(family+'.vive'),'perf_'+family,'vive_'+family]))
                command([a.cc,'-O3','-std=c11','-march=x86-64-v3','-I',CORE/'runtime','-c',unit,'-o',obj])
                objects.extend(['-Clink-arg='+str(obj)])
            command([a.rustc,'--edition=2021','-Copt-level=3','-Ctarget-cpu=x86-64-v3',
                     HERE/'clock.rs',*objects,'-o',out/'clock'])
            for case,arm in itertools.product(cases,arms):
                sample(case,arm,1,'check')
            for family in families:
                calls = [Call('perf_' + family, (n, mode, passes, raw),
                              expected(family, n, mode, passes), fuel=2_000_000)
                         for n, mode, passes, raw in itertools.product(
                             (0, 1, 5, 17, 64), (0, 1), (0, 1, 16), (0, 1))]
                check_calls(HERE / (family + '.vive'), calls, CORE)
            environment=dict(source=command(['git','-C',CORE,'rev-parse','HEAD']).strip(),
                             compiler=a.compiler_revision,native=str(a.native),cc=command([a.cc,'--version']).splitlines()[0],
                             rust=command([a.rustc,'--version']).strip(),machine=platform.uname().machine,
                             cpu_model=next(s.split(':',1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')),
                             cases=cases,blocks=2*len(arms) if comparison else 9,target_ns=380000000 if comparison else 350000000)
            if comparison:
                environment['before_source']=command(['git','-C',a.before_core,'rev-parse','HEAD']).strip()
                environment['arms']=arms
            if cpp_map:
                environment.update(cpp_map=True,cxx=command([a.cxx,'--version']).splitlines()[0])
            (out/'environment.json').write_text(json.dumps(environment,indent=2)+'\n')
            return
        rng=random.Random(34173)
        prior={}
        if a.confirm_from:
            prior_full=[json.loads(l) for l in (a.confirm_from/'time.jsonl').read_text().splitlines()]
            prior_full=[r for r in prior_full if r['stage']=='full']
            short={tuple(r['case']) for r in prior_full if int(r['stdout'].split()[0])<180000000}
            cases=[c for c in cases if c in short]
            for case,arm in itertools.product(cases,arms):
                prior[case,arm]=statistics.median(int(r['stdout'].split()[0])/r['reps']
                    for r in prior_full if tuple(r['case'])==case and r['arm']==arm)
            env.update(cases=cases,target_ns=420000000,confirmation_of=str(a.confirm_from))
            (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
        order=list(itertools.product(cases,arms))
        rng.shuffle(order)
        repeats={}
        for case,arm in order:
            t=prior.get((case,arm)) or sample(case,arm,1,'pilot')
            pilot=max(1,math.ceil(40000000/t))
            elapsed=sample(case,arm,pilot,'pilot')
            if comparison:
                pilot=max(1,math.ceil(pilot*180000000/elapsed))
                elapsed=sample(case,arm,pilot,'pilot')
            repeats[case,arm]=max(1,math.ceil(pilot*env['target_ns']/elapsed))
            if prior:
                repeats[case,arm]=max(repeats[case,arm],math.ceil(env['target_ns']/prior[case,arm]))
        times={}
        for block in range(env['blocks']):
            cells=list(cases)
            rng.shuffle(cells)
            for case in cells:
                base=(CASES.index(case)+block)%len(arms)
                for pos in range(len(arms)):
                    arm=arms[(base+pos)%len(arms)]
                    reps=repeats[case,arm]
                    ns=sample(case,arm,reps,'full',block,pos)
                    times[case,arm,block]=ns/reps
        if comparison:
            compare.ratios(out,cases,times,env['blocks'],cpp_map)
            return
        with (out/'ratios.tsv').open('w') as f:
            print('family\tn\tmode\tpasses\ttyped_ns\tq25_typed_raw\tmedian_typed_raw\tq75_typed_raw\tq25_typed_rust\tmedian_typed_rust\tq75_typed_rust',file=f)
            for case in cases:
                native=[times[case,'typed',b] for b in range(env['blocks'])]
                result=[*case,statistics.median(native)]
                for arm in ('raw','rust'):
                    paired=sorted(t/times[case,arm,b] for b,t in enumerate(native))
                    result.extend((paired[2],paired[4],paired[6]))
                print(*result,sep='\t',file=f)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cpp-map',action='store_true',help='include std::unordered_map in the paired map-only study')
    parser.add_argument('--cxx',default=os.environ.get('CXX','g++-13'))
    parser.add_argument('--before-core',type=Path,help='compile the baseline map/set with this compiler and time both versions in one executable')
    parser.add_argument('--native',type=Path,default=CORE/'.lake/build/bin/nativeC')
    parser.add_argument('--compiler-revision')
    parser.add_argument('--rustc',default=os.environ.get('RUSTC','rustc'))
    parser.add_argument('--cc',default=os.environ.get('CC','gcc-13'))
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--confirm-from',type=Path)
    args=parser.parse_args()
    if args.cpp_map and args.cpu is None and not args.before_core:
        parser.error('--cpp-map builds a paired study and requires --before-core')
    main(args)
