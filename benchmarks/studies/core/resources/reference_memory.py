#!/usr/bin/env python3
"""Replay the reference-machine invocation and compiled disposer independently of C emission."""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from time import perf_counter
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.research import reference
from benchmarks.studies.core.compiler_exports.sources import Request, materialize

SHAPES = [('record',8,8192), ('buffer',256,256), ('compact',256,256), ('indexed',256,256), ('buffer',4096,24)]


def counted(argv, env, target):
    child = subprocess.run(['valgrind','--tool=callgrind','--cache-sim=no','--branch-sim=no',
                            '--callgrind-out-file='+str(target),'--log-file='+str(target.with_suffix('.log')),*argv],
                           env=env, capture_output=True, text=True, check=True)
    with target.open() as data:
        for line in data:
            if line.startswith('summary: '):
                return int(line.split()[1]), child.stdout.strip()
    raise ValueError(f'{target} has no completed instruction count')


def run(args, out):
    cores = {name: core.resolve() for name,core in [('original',args.original_core),('trial',args.trial_core),
                                                   ('before',args.before_core),('after',args.core)] if core}
    probes, references, counts, clocks, setup = {}, [], [], [], []
    all_cases = args.all_cases or args.full
    shapes = SHAPES if all_cases else [('buffer', 256, 256)]
    denials = (0, 1, 3) if all_cases or args.check_only else (0, 3)
    if args.check_only:
        shapes = [('record',8,8),('buffer',4096,2)]
    for arm,core in cores.items():
        d=out/arm;d.mkdir(parents=True);env=dict(os.environ,VIVE_STDLIB=str(core/'std'),LEAN_NUM_THREADS='1')
        source=materialize(args.repo,d/'source',Request('returns','core/bench/resource/fault-stack/returns.vive','main','1cf238635'),
                           reference.older_core(core))
        for deny in denials:
            argv=[core/'.lake/build/bin/nativeC','reference',source,'main','--deny-allocation',str(deny)]
            if args.check_only:
                result=subprocess.check_output(argv,env=env,text=True).strip();ir=None
            else:
                ir,result=counted(argv,env,d/f'reference-{deny}.callgrind')
            references.append(dict(arm=arm,deny_allocation=deny,guest_instructions=ir,receipt=result))
        start = perf_counter()
        probe = (args.built.resolve()/arm/'ReleaseBench' if args.built else
                 reference.executable(d,SimpleNamespace(core=core,lake=args.lake),
                                      ROOT/'core/bench/resource/fault-stack/timing/ReleaseBench.lean'))
        setup.append(dict(arm=arm, prepared=bool(args.built), seconds=perf_counter()-start))
        probes[arm]=(probe,env)
        for mode, length, full_repetitions in shapes:
            reps = full_repetitions if args.full else max(2,min(full_repetitions,4096//length))
            argv=[probe,mode,str(length),str(reps)]
            if args.check_only:
                text=subprocess.check_output(argv,env=env,text=True);ir=None
            else:
                ir,text=counted(argv,env,d/f'dispose-{mode}-{length}.callgrind')
            _,digest=map(int,text.split());counts.append(dict(arm=arm,shape=mode,length=length,repetitions=reps,guest_instructions=ir,digest=digest))
    if not args.check_only:
        for block in range(args.samples):
            for i,(mode,length,full_repetitions) in enumerate(shapes):
                reps=full_repetitions if args.full else max(2,min(full_repetitions,4096//length))
                order=list(cores);random.Random(args.seed+len(shapes)*block+i).shuffle(order)
                for pos,arm in enumerate(order):
                    probe,env=probes[arm];elapsed,digest=map(int,subprocess.check_output([probe,mode,str(length),str(reps)],env=env).split())
                    clocks.append(dict(block=block,position=pos,arm=arm,shape=mode,length=length,repetitions=reps,elapsed_ns=elapsed,digest=digest))
    for mode,length,_ in shapes:
        seen={r['digest'] for r in [*counts,*clocks] if r['shape']==mode and r['length']==length}
        if len(seen)!=1:raise ValueError(f'{mode}-{length}: compiled disposers disagree: {seen}')
    for deny in denials:
        if len({r['receipt'] for r in references if r['deny_allocation']==deny})!=1:
            raise ValueError(f'reference receipts disagree when denying allocation {deny}')
    return dict(study='core-reference-memory-execution',disposer_setup=setup,issuers={a:reference.core_info(c) for a,c in cores.items()},
                check_only=args.check_only,full_shape_repetitions=args.full,seed=args.seed,reference_calls=references,disposer_ir=counts,clocks=clocks)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--core',type=Path,default=ROOT/'core');ap.add_argument('--before-core',type=Path)
    ap.add_argument('--original-core',type=Path);ap.add_argument('--trial-core',type=Path)
    ap.add_argument('--repo',type=Path,default=ROOT);ap.add_argument('--lake');ap.add_argument('--samples',type=int,default=4)
    ap.add_argument('--built',type=Path,help='reuse the matched per-issuer ReleaseBench programs in an earlier --artifacts directory')
    ap.add_argument('--all-cases',action='store_true',help='run all three deny histories and five disposer shapes with bounded repetition counts')
    ap.add_argument('--seed',type=int,default=419);ap.add_argument('--full',action='store_true',help='use all original 8,192/256/24 repetition counts')
    ap.add_argument('--check-only',action='store_true');ap.add_argument('--artifacts',type=Path);ap.add_argument('--report',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-reference-memory-') as temp:
        out=(args.artifacts or Path(temp)).resolve();out.mkdir(parents=True,exist_ok=True)
        text=json.dumps(run(args,out),indent=2)+'\n'
        if args.report:args.report.write_text(text)
        else:print(text,end='')

if __name__=='__main__':main()
