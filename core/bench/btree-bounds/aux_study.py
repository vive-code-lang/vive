"""Time complete auxiliary prefix walks against the actual Rust76 MemoryNodeStore."""
import argparse
from functools import partial
import itertools
import json
import math
import os
from pathlib import Path
import random
import statistics
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = (1 << 64) - 1

sys.path.insert(0,str(HERE.parent))
from defra_release import rust_command
from process_journal import logged

ARMS = ('range','reseek','store','direct')
CASES = [(n,width,8,0) for n in (96,3072,24576) for width in (1,16,256)]
CASES += [(n,64,64,32) for n in (3072,24576)]
CASES += [(n,0,8,0) for n in (96,3072,24576)]


def corpus(out,n,width,payload_len,common):
    stride = width or 16
    stem = f'{n}-{width}-{payload_len}-{common}'
    tags = (0,2,255)
    prefix = b'post\0' + bytes([0xcf])*common
    keys = [prefix+(i//(3*stride)).to_bytes(4,'big')+i.to_bytes(4,'big') for i in range(n)]
    records = bytearray()
    resident = {}
    def insert(rank, update):
        k = keys[rank];tag=tags[rank%3]
        v=bytes((j*11+rank+int(update))&255 for j in range(payload_len))
        records.extend(bytes((tag,len(k),len(v)))+k+v)
        resident[tag,k]=v
    for i in range(n):
        insert(i//2 if i%2==0 else n-i//2-1,False)
    for i in range(1,n,31):
        insert(i,True)
    groups = {}
    for (tag,k),v in sorted(resident.items()):
        groups.setdefault((tag,k[:-4]),[]).append(bytes((len(k),len(v)))+k+v)
    qs = list(groups) if width else []
    random.Random(76013).shuffle(qs)
    if qs: qs.extend(((1,prefix),(255,prefix+b'\xff'*4)))
    wire = b''.join(bytes((tag,len(q)))+q for tag,q in qs)
    image = {k:b''.join(v) for k,v in groups.items()}
    h = 7
    passes = 3 if width else 0
    for _ in range(passes):
        for q in qs:
            data = image.get(q,b'')
            h = ((h*33+len(groups.get(q,())))*33+len(data))&MASK
            for b in data:
                h=(h*33+b)&MASK
    (out/(stem+'.rows')).write_bytes(records)
    (out/(stem+'.queries')).write_bytes(wire)
    return dict(stem=stem,n=n,width=width,payload=payload_len,common=common,queries=len(qs),passes=passes,
                scratch=max(map(len,image.values())),result=h,records_bytes=len(records),query_bytes=len(wire),
                callbacks=sum(len(groups.get(q,())) for q in qs)*passes)


def main(args):
    out=args.out.resolve()
    if args.cpu is None:out.mkdir()
    else:os.sched_setaffinity(0,{args.cpu})
    arms=('range','forward','reseek','store','direct') if args.directional else ARMS
    with (out/('build.jsonl' if args.cpu is None else 'time.jsonl')).open('x') as journal:
        run=partial(logged,journal)
        def sample(arm,c,reps,stage,b=None,pos=None):
            stem=c['stem']
            ns,h=map(int,run([out/'clock',arm,out/(stem+'.rows'),out/(stem+'.queries'),c['scratch'],c['passes'],reps,c['result']],
                             stage=stage,arm=arm,case=stem,reps=reps,block=b,position=pos).split())
            assert h==(c['result']*reps)&MASK
            return ns
        if args.cpu is None:
            cc=os.getenv('CC','gcc-13')
            (out/'unit.c').write_text(run([CORE/'.lake/build/bin/nativeC','export',HERE/'aux.vive','aux_sweep','vive_aux_sweep']))
            run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',CORE/'runtime','-c',out/'unit.c','-o',out/'unit.o'])
            cmd=rust_command(args.rustc,args.target,args.db_build,('bytes','futures'),['-Clink-arg='+str(out/'unit.o')])
            run([*cmd,HERE/'aux_clock.rs','-o',out/'clock'])
            cases=[corpus(out,*c) for c in CASES]
            env=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),cc=run([cc,'--version']).splitlines()[0],
                     rustc=run([args.rustc,'--version']).strip(),target=str(args.target),db_build=args.db_build,
                     db_source='76e33a06a85d4e5108a59f2aac92070df70e51de',arms=arms,cases=cases)
            (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
            if args.reference:
                prior=args.reference.resolve()
                assert json.loads((prior/'environment.json').read_text())['cases']==cases
                for c in cases:
                    for ext in ('rows','queries'):
                        name=c['stem']+'.'+ext
                        run(['cmp',out/name,prior/name])
            for c,arm in itertools.product(cases,arms):sample(arm,c,1,'check')
            return
        env=json.loads((out/'environment.json').read_text());cases=env['cases'];arms=tuple(env['arms'])
        counts={};target=290e6 if 'forward' in arms else 250e6
        for c in cases:
            t=min(sample(a,c,1,'pilot',0) for a in arms)
            probe=max(1,math.ceil(60e6/t))
            steady=min(sample(a,c,probe,'pilot',1) for a in reversed(arms))
            counts[c['stem']]=max(1,math.ceil(target/t),math.ceil(target*probe/steady))
        if 'forward' in arms:
            base=[0,1,4,2,3]
            orders=[tuple(arms[(i+shift)%5] for i in seq) for seq in (base,base[::-1]) for shift in range(5)]
        else:
            orders=[tuple(arms[i] for i in row) for row in ((0,1,3,2),(1,2,0,3),(2,3,1,0),(3,0,2,1))]*2
        schedule=list(itertools.product(cases,enumerate(orders)))
        random.Random(760121).shuffle(schedule)
        timings={}
        for c,(b,order) in schedule:
            for pos,arm in enumerate(order):
                timings[c['stem'],b,arm]=sample(arm,c,counts[c['stem']],'full',b,pos)
        with (out/'ratios.tsv').open('x') as dest:
            controls=('reseek','store','direct','range') if 'forward' in arms else ('reseek','store','direct')
            fields=[f'{q}_{arm}' for arm in controls for q in ('q25','median','q75')]
            print('n','width','payload','common','arm','ns_per_lifecycle',*fields,sep='\t',file=dest)
            for c,arm in itertools.product(cases,arms):
                stem=c['stem'];data=[timings[stem,b,arm] for b in range(len(orders))]
                row=[c[k] for k in ('n','width','payload','common')]+[arm,f'{statistics.median(data)/counts[stem]:.2f}']
                for control in controls:
                    q=statistics.quantiles([t/timings[stem,b,control] for b,t in enumerate(data)],n=4,method='inclusive')
                    row.extend(f'{x:.5f}' for x in q)
                print(*row,sep='\t',file=dest)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('out','rustc','target'):p.add_argument('--'+k,required=True,type=Path)
    p.add_argument('--db-build',required=True);p.add_argument('--cpu',type=int)
    p.add_argument('--directional',action='store_true');p.add_argument('--reference',type=Path)
    main(p.parse_args())
