"""Compare two host range implementations at matched function addresses."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import random

from measure import EXPORTS, HERE, MASK, TASKS, expected, run, scalar_limit

RANGES = ('mixed-ok', 'mixed-overlap', 'mixed-overflow', 'frame-ok', 'frame-overlap', 'frame-refuse')
LAYOUTS = (16,32,64)
ARMS = ('parent','candidate')
SEED = 20261028


@cache
def range_digest(task, calls):
    value = byte = 0
    for i in range(calls):
        if task == 'mixed-ok':
            term = 38*(i & 31) + 33 + 9 + 17 + 37
        elif task == 'frame-ok':
            term = 0x100000001 + 3*((i & 31) + 0x200000002) + 17 + (i & 255)
        else:
            if task == 'frame-refuse':
                byte = i & 255
            term = -4 + byte
        value = (33*value+term)&MASK
    return value


def build(core, port, out, cc):
    compiler = core / '.lake/build/bin/nativeC'
    flags = ['-std=c11','-O3','-march=x86-64-v3','-I',core/'runtime']
    def obj(source, name):
        run(cc,*flags,'-c',source,'-o',out/name)
    obj(HERE/'clock.c','clock.o')
    obj(HERE/'range_clock.c','range-clock.o')
    borrowed = port/'native_query/borrowed.vive'
    scalar = out/'limit-scalar.vive'
    scalar.write_text(scalar_limit(borrowed))
    addresses = {}
    for pad in LAYOUTS:
        asm = out/f'pad-{pad}.S'
        asm.write_text(f'.text\n.p2align 6\n.fill {pad},1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        run(cc,'-c',asm,'-o',out/f'pad-{pad}.o')
    for task, entry in zip((*TASKS,'scalar','mixed','frame'),(*EXPORTS,'limit_action','mixed','frame_shape')):
        if task in ('limit','cursor'):
            source = borrowed
        elif task == 'scalar':
            source = scalar
        elif task == 'mixed':
            source = core/'bench/read-span/host/entries.vive'
        elif task == 'frame':
            source = core/'bench/host-results/results.vive'
        else:
            source = core/'std/search.vive'
        symbol = 'vive_mix' if task == 'mixed' else 'vive_frame' if task == 'frame' else 'vive_entry'
        unit = out/(task+'.c')
        unit.write_text(run(compiler,'export',source,entry,symbol).stdout)
        obj(unit,task+'.o')
        if task in ('mixed','frame'):
            continue
        signature = 'const uint64_t *p, size_t n, uint64_t key, uint64_t *out'
        if task == 'scalar':
            decl = ', '.join(['uint64_t'] * 5 + ['uint64_t *'])
            body = 'if (n < 5) return false; return vive_entry(p[0],p[1],p[2],p[3],p[4],out);'
        elif task in ('limit','cursor'):
            decl,body = 'const uint64_t *, size_t, uint64_t *','return vive_entry(p,n,out);'
        else:
            decl,body = signature,'return vive_entry(p,n,key,out);'
        bridge = out/(task+'-bridge.c')
        bridge.write_text(f'#include "vive_core.h"\nextern bool vive_entry({decl});\nbool bench_call({signature}) {{ {body} }}\n')
        obj(bridge,task+'-bridge.o')
        for pad in LAYOUTS:
            app = out/f'{task}-{pad}'
            run(cc,out/'clock.o',out/(task+'-bridge.o'),out/f'pad-{pad}.o',out/(task+'.o'),'-o',app)
            addresses[task,pad] = address(app,symbol)
    for task,second,symbol in [('mixed','frame','vive_mix'),('frame','mixed','vive_frame')]:
        for pad in LAYOUTS:
            app = out/f'{task}-{pad}'
            run(cc,out/'range-clock.o',out/(second+'.o'),out/f'pad-{pad}.o',out/(task+'.o'),'-o',app)
            addresses[task,pad] = address(app,symbol)
    return addresses


def address(app, symbol):
    line = next(line for line in run('nm','-S','--radix=d',app).stdout.splitlines() if line.endswith(' T '+symbol))
    addr,size,_,_=line.split()
    return int(addr)%64,int(size)


def main(args):
    os.sched_setaffinity(0,{args.cpu})
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    cc = os.environ.get('CC','clang')
    positions = {}
    for arm in ARMS:
        dest = out/arm
        dest.mkdir(exist_ok=True)
        positions[arm] = build(getattr(args,arm).resolve(),args.ports.resolve(),dest,cc)
    for key,(pos,_) in positions['parent'].items():
        assert pos == key[1]%64 == positions['candidate'][key][0],key
    for name in (*TASKS,'scalar','mixed','frame'):
        assert (out/'parent'/(name+'.c')).read_bytes() == (out/'candidate'/(name+'.c')).read_bytes(),name

    cases = [('limit',5),('cursor',4),('scalar',5)]
    cases += [(t,n) for t in ('lower','upper','binary') for n in (64,4096,65536)]
    cases += [(t,0) for t in RANGES]
    def call(arm,task,n,pad,count):
        if task in RANGES:
            method = task.split('-')[0]
            r = run(out/arm/f'{method}-{pad}',str(RANGES.index(task)),str(count))
            want = range_digest(task,count)
        else:
            base = 'limit' if task == 'scalar' else task
            r = run(out/arm/f'{task}-{pad}',str(TASKS.index(base)),str(n),str(count))
            want = expected(base,n,count)
        ns,d = map(int,r.stdout.split())
        assert d == want,(task,n,arm,pad,d,want)
        return ns,d
    cells = [(t,n,p) for t,n in cases for p in LAYOUTS]
    for task,n,pad in cells:
        for arm in ARMS:
            call(arm,task,n,pad,8192)
    rng=random.Random(SEED)
    started=datetime.now(timezone.utc).isoformat()
    with (out/'timings.tsv').open('w',buffering=1) as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['trial','task','n','address_mod_64','position','arm','cpu','calls','elapsed_ns','digest'])
        for trial in range(32):
            for task,n,pad in rng.sample(cells,len(cells)):
                count=32768 if task in ('lower','upper','binary') else 131072
                for pos,arm in enumerate(ARMS if trial%2==0 else ARMS[::-1]):
                    ns,d=call(arm,task,n,pad,count)
                    w.writerow([trial,task,n,pad%64,pos,arm,args.cpu,count,ns,d])
    with (out/'layout.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['arm','task','padding','address_mod_64','text_bytes'])
        for arm in ARMS:
            for (task,pad),(pos,size) in positions[arm].items():w.writerow([arm,task,pad,pos,size])
    env=dict(parent=args.parent_revision,candidate=args.candidate_revision,port=args.port_revision,
             cpu=args.cpu,seed=SEED,started=started,finished=datetime.now(timezone.utc).isoformat(),
             cc=run(cc,'--version').stdout.splitlines()[0],flags=['-std=c11','-O3','-march=x86-64-v3'])
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('parent','candidate','ports','out'):p.add_argument('--'+name,required=True,type=Path)
    for name in ('parent','candidate','port'):p.add_argument('--'+name+'-revision',required=True)
    p.add_argument('--cpu',required=True,type=int)
    main(p.parse_args())
