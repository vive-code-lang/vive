"""Time compiler-selected constant loads with both entry addresses matched."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import random
import sys

from check import many

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE/'bench/read-span/timing'))
from measure import MASK, expected, run
from measure_ranges import address

ARMS = ('parent','candidate')
PADS = (16,32,64)
SEED = 20261029
CASES = [('limit',5),('cursor',4),('lower',4096)]
CASES += [(mode,n) for mode in ('start','middle','either') for n in (0,3,5,7,19)]
CASES += [('many',n) for n in (0,3,15,16,17,18,19,31)]


@cache
def digest(case,n,calls):
    if (case == 'limit' and n < 5) or (case == 'cursor' and n < 4):
        value = 0
        for _ in range(calls):
            value = (33*value + MASK) & MASK
        return value
    if case in ('limit','cursor','lower'):
        return expected(case,n,calls)
    data=[(i//3)*2 for i in range(n)]
    def observe(skip):
        values=[11,22,33,44]
        status=0
        for j,i in enumerate((2,0,4,6)):
            if skip and j==0: continue
            if i>=n:
                status=9+j
                break
            values[j]=data[i]
        for v in values: status=(257*status+v)&MASK
        return status
    even,odd=observe(case=='middle'),observe(case in ('middle','either'))
    state=82733
    keys=[]
    for _ in range(1024):
        for _ in range(6):
            state ^= (state << 13) & MASK
            state ^= state >> 7
            state ^= (state << 17) & MASK
        keys.append(state%(2*(n//3+1)))
    value=0
    for i in range(calls):
        if case=='many':
            term=data[min(18,n-1)] if n else 77
        else:
            term=odd if keys[i&1023]&1 else even
        value=(33*value+term+17)&MASK
    return value


def build(core,ports,out,cc):
    flags=['-std=c11','-O3','-march=x86-64-v3','-I',core/'runtime']
    def obj(src,dest): run(cc,*flags,'-c',src,'-o',dest)
    out.mkdir(exist_ok=True)
    obj(CORE/'bench/read-span/timing/clock.c',out/'clock.o')
    for pad in PADS:
        asm=out/f'pad-{pad}.S'
        asm.write_text(f'.text\n.p2align 6\n.fill {pad},1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        run(cc,'-c',asm,'-o',out/f'pad-{pad}.o')
    generated=out/'many.vive'
    generated.write_text(many())
    entries=[
        ('limit',ports/'native_query/borrowed.vive','limit_action'),
        ('cursor',ports/'native_query/borrowed.vive','backward_next'),
        ('lower',core/'std/search.vive','lower_bound'),
        ('observe',HERE/'reads.vive','observe'),
        ('many',generated,'many'),
    ]
    addresses={}
    for task,source,entry in entries:
        unit=out/(task+'.c')
        unit.write_text(run(core/'.lake/build/bin/nativeC','export',source,entry,'vive_entry').stdout)
        obj(unit,out/(task+'.o'))
        for case in (('start','middle','either') if task=='observe' else [task]):
            sig='const uint64_t *p, size_t n, uint64_t key, uint64_t *out'
            if task in ('limit','cursor','many'):
                decl='const uint64_t *, size_t, uint64_t *'; args='p,n,out'
            else:
                decl=sig
                mode={'start':'0','middle':'1','either':'key & 1'}.get(case,'key')
                args=f'p,n,{mode},out'
            bridge=out/(case+'-bridge.c')
            bridge.write_text(f'#include "vive_core.h"\nextern bool vive_entry({decl});\nbool bench_call({sig}) {{ return vive_entry({args}); }}\n')
            obj(bridge,out/(case+'-bridge.o'))
            for pad in PADS:
                app=out/f'{case}-{pad}'
                run(cc,out/'clock.o',out/(case+'-bridge.o'),out/f'pad-{pad}.o',out/(task+'.o'),'-o',app)
                addresses[case,pad]=address(app,'vive_entry')
    return addresses


def main(args):
    os.sched_setaffinity(0,{args.cpu})
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    cc=os.environ.get('CC','clang')
    positions={arm:build(getattr(args,arm).resolve(),args.ports.resolve(),out/arm,cc) for arm in ARMS}
    for (case,pad),(pos,size) in positions['parent'].items():
        assert pos==pad%64==positions['candidate'][case,pad][0]
    def call(arm,case,n,pad,calls):
        kind=0 if case=='limit' else 1 if case=='cursor' else 2
        ns,d=map(int,run(out/arm/f'{case}-{pad}',str(kind),str(n),str(calls)).stdout.split())
        assert d==digest(case,n,calls),(arm,case,n,pad,d)
        return ns,d
    cases = list(CASES)
    if args.short_frames:
        cases += [('limit', n) for n in (0,1,4)] + [('cursor', n) for n in (0,1,3)]
    cells=[(t,n,pad) for t,n in cases for pad in PADS]
    for t,n,pad in cells:
        for arm in ARMS: call(arm,t,n,pad,8192)
    rng=random.Random(SEED)
    started=datetime.now(timezone.utc).isoformat()
    with (out/'timings.tsv').open('w',buffering=1) as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['trial','task','n','address_mod_64','position','arm','cpu','calls','elapsed_ns','digest'])
        for trial in range(32):
            for t,n,pad in rng.sample(cells,len(cells)):
                calls=32768 if t=='lower' else 131072
                for j,arm in enumerate(ARMS if trial%2==0 else ARMS[::-1]):
                    ns,d=call(arm,t,n,pad,calls)
                    w.writerow([trial,t,n,pad%64,j,arm,args.cpu,calls,ns,d])
    with (out/'layout.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['arm','case','padding','address_mod_64','public_text_bytes'])
        for arm in ARMS:
            for (task,pad),(pos,size) in positions[arm].items():w.writerow([arm,task,pad,pos,size])
    env=dict(parent=args.parent_revision,candidate=args.candidate_revision,port=args.port_revision,cpu=args.cpu,
             seed=SEED,cc=run(cc,'--version').stdout.splitlines()[0],flags=['-std=c11','-O3','-march=x86-64-v3'],
             short_frames=args.short_frames,started=started,finished=datetime.now(timezone.utc).isoformat())
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('parent','candidate','ports','out'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('parent','candidate','port'):p.add_argument('--'+name+'-revision',required=True)
    p.add_argument('--cpu',type=int,required=True)
    p.add_argument('--short-frames',action='store_true',help='also time incomplete limit and cursor inputs')
    main(p.parse_args())
