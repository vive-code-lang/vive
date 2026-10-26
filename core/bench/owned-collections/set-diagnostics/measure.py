"""Compare the current and previous dense-set probes on two orders of owning keys."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK, SIZES, build, invoke, measure, run
sys.path.insert(0, str(HERE.parent))
from oracle import digest as collection_digest, key

CASES = [(order,reserve) for order in ('ordered','mixed') for reserve in (0,1)]
ARMS = ('vive','rust','cpp','previous')


@cache
def digest(order, n, reserve):
    if order == 'ordered':
        return collection_digest('set', n)
    live = {key(i) for i in range(n)}
    h = 0
    pos = 109 % n
    for _ in range(n):
        h = (h*33 + int(key(pos) in live)) & MASK
        pos = (pos+2654435761) % n
    h = (h*33 + int(key(n) in live)) & MASK
    pos = 24690 % n
    for _ in range(n//2):
        k = key(pos)
        live.remove(k)
        for w in (k[0], *k[1]):
            h = (h*33 + w) & MASK
        pos = (pos+2*2246822509) % n
    return h


def compile_order(out, order, previous):
    dst = out/order
    srcroot = dst/'src'
    src = srcroot/'core/bench/owned-collections'
    std = srcroot/'core/std'
    src.mkdir(parents=True,exist_ok=True)
    std.mkdir(parents=True,exist_ok=True)
    set_source = std/'owned_hash_set.vive'
    shutil.copyfile(CORE/'std/owned_hash_set.vive',set_source)
    for name in ('set.vive','records.vive','collections.cpp','collections.rs','word_hash.rs'):
        shutil.copyfile(HERE.parent/name,src/name)
    if order == 'mixed':
        run('patch','--fuzz=0','--forward','-p1','-d',srcroot,'-i',HERE/'shuffled-workload.patch')
    for ext in ('cpp','rs'):
        shutil.copyfile(src/f'collections.{ext}',src/f'controls.{ext}')
    info = build(dst,CORE/'.lake/build/bin',src,('set',))
    shutil.copyfile(previous,set_source)
    prev = dst/'previous.c'
    prev.write_text(run(CORE/'.lake/build/bin/nativeC','export',src/'set.vive','set_run','vive_set').stdout)
    cc = os.getenv('CC','clang')
    obj = dst/'previous.o'
    run(cc,*info['c_flags'],'-std=c11','-I',CORE/'runtime','-c',prev,'-o',obj)
    for suffix in ('','-audit'):
        for arm in ARMS[:-1]:
            shutil.copy2(dst/f'set-{arm}{suffix}',out/f'{order}-{arm}{suffix}')
        clock = dst/f'set-vive{suffix}-clock.o'
        run(cc,clock,*([dst/'audit.o'] if suffix else []),obj,'-pthread','-lm','-ldl','-o',out/f'{order}-previous{suffix}')
    return info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--previous-set', required=True, type=Path)
    parser.add_argument('--previous-revision', required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--cpu', type=int)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    start = datetime.now(timezone.utc).isoformat()
    env = compile_order(out,'ordered',args.previous_set)
    compile_order(out,'mixed',args.previous_set)
    with (out/'allocations.tsv').open('w') as f:
        write = csv.writer(f,delimiter='\t',lineterminator='\n').writerow
        write(('case','n','mode','app','allocations','frees','resizes','size16','digest','malloc','calloc','initial_realloc'))
        for order,reserve in CASES:
            for n in (4,16,32,*SIZES):
                for app in ARMS:
                    invoke(out,order,n,reserve,app,oracle=digest)
                    if n in SIZES:
                        _,line = invoke(out,order,n,reserve,app,audit=True,oracle=digest)
                        m,c,initial,frees,resizes,size16 = map(int,line.split())
                        assert m+c+initial == frees and size16 == 3*n+1
                        write((order,n,reserve,app,m+c+initial,frees,resizes,size16,digest(order,n,reserve),m,c,initial))
    print('All four arms matched both sequence oracles and the allocation census.', flush=True)
    if args.cpu is not None:
        env.update(cpu=args.cpu,cpu_model=next(line.split(':',1)[1].strip() for line in
                   Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),blocks=24,repeats=8)
        measure(out,args.cpu,CASES,digest,repeats=8,apps=ARMS)
    env.update(source_revision=args.source_revision,previous_revision=args.previous_revision,
               run_start_utc=start,run_end_utc=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__ == '__main__':
    main()
