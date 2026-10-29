"""Measure a double-ended range drain with and without deque construction and destruction."""
from collections import deque
import csv
import json
import os
from pathlib import Path
import subprocess as sp
import sys
from client import CORE,HERE,make

issuer,out=map(Path,sys.argv[1:])
out.mkdir()
sys.path.insert(0,str(CORE/'bench/owned-vector'))
from scoped_ir import read
bins=issuer/'.lake/build/bin'
cc,cxx='/usr/bin/clang-18','/usr/bin/clang++-18'
rustc=os.environ.get('RUSTC','rustc')
def run(argv):
    p=sp.run(argv,capture_output=True,text=True,env=os.environ|{'LD_BIND_NOW':'1'})
    if p.returncode:raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1600:]))
    return p.stdout

driver=out/'main.c'
driver.write_text('''#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_drain(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
    if(argc!=8)return 2;
    uint64_t x[7],h=0;
    for(int i=0;i<7;++i)x[i]=strtoull(argv[i+1],NULL,10);
    if(!vive_drain(x[0],x[1],x[2],x[3],x[4],x[5],x[6],&h))return 1;
    printf("%" PRIu64 "\\n",h);
}''')
flags=['-O3','-march=x86-64-v3']
run([cc,*flags,'-c',driver,'-o',out/'main.o'])
def cases(n):
    bounds = [
        ('whole', 0, n, 0, n),
        ('prefix', 0, n // 4, 0, 0),
        ('suffix', 3 * n // 4, n, 1, 0),
        ('near-front', n // 8, 3 * n // 8, 0, 0),
        ('near-back', 5 * n // 8, 7 * n // 8, 1, 0),
        ('partial-alternating', n // 4, 3 * n // 4, 2, n // 8),
        ('empty', n // 2, n // 2, 0, 1),
    ]
    return [(label, (n, n, n // 3, lo, hi, style, limit))
            for label, lo, hi, style, limit in bounds]

def expected(case):
    _, n, front, lo, hi, style, limit = case
    ring = [*range(front - 1, -1, -1), *range(front, n)]
    pending = deque(ring[lo:hi])
    mask = (1 << 64) - 1
    def fold(h, item):
        return ((33 * h + item) * 33 + (item & 3)) & mask
    h = 11
    for seen in range(limit):
        h = (33 * h + len(pending)) & mask
        if not pending:
            break
        back = style == 1 or (style == 2 and seen % 2 == 1)
        h = fold(h, pending.pop() if back else pending.popleft())
    h = (33 * h + (9 if pending else 7)) & mask
    survivors = ring[:lo] + ring[hi:]
    h = (33 * h + len(survivors)) & mask
    for item in survivors:
        h = fold(h, item)
    return h

controls=[];profiles=[];refs=[];ratios=[]
for kind in ('word','owner'):
    d=out/kind;d.mkdir();source=make(d,kind)
    unit=run([bins/'nativeC','export',source,'drained','vive_drain'])
    (d/'unit.c').write_text(unit)
    name=run(['lean','--run',CORE/'bench/slice-match/query-only/Worker.lean',source,'drained','drain_range']).strip()
    before='static inline bool '+name+'('
    assert unit.count(before)==2
    (d/'outlined.c').write_text(unit.replace(before,'__attribute__((noinline)) bool xatu_drain(').replace(name+'(','xatu_drain('))
    owned=kind=='owner'
    for role in ('vive','clang','rust'):
        if role=='rust':
            archive=d/'stock.a'
            run([rustc,'--edition=2021','--crate-type','staticlib','-C','opt-level=3','-C','target-cpu=x86-64-v3',
                 '-C','panic=abort',*(['--cfg','owned'] if owned else []),HERE/'cost.rs','-o',archive])
            run([cc,out/'main.o',archive,'-ldl','-lpthread','-lm','-o',d/role])
        else:
            link=cc if role=='vive' else cxx
            opts=['-std=c11','-I',issuer/'runtime'] if role=='vive' else ['-std=c++20','-stdlib=libstdc++']
            if owned:opts+=['-DOWNED']
            source_file=d/'outlined.c' if role=='vive' else HERE/'cost.cpp'
            run([link,*flags,*opts,'-c',source_file,'-o',d/(role+'.o')])
            run([link,d/(role+'.o'),out/'main.o','-ldl','-lm','-pthread','-o',d/role])
        for n in (0,1,7,32,4096,65536):
            for label,case in cases(n):
                h=int(run([d/role,*map(str,case)]))
                assert h==expected(case),(kind,role,label,case,h)
                controls.append((kind,role,label,case,h))
    for n in (0,7):
        for label,case in cases(n):
            ref=json.loads(run([bins/'nativeC','reference',source,'drained',*map(str,case),'--fuel','1000000']))
            assert ref==dict(status='ok',result=expected(case))
            refs.append((kind,label,case,ref))
    for n in (4096,65536):
        for label,case in cases(n):
            row=dict(kind=kind,n=n,operation=label)
            for role in ('vive','clang','rust'):
                edge=None
                for scope,root in [('whole','vive_drain'),('region','xatu_drain')]:
                    path=d/f'{role}-{n}-{label}-{scope}.callgrind'
                    h=int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no',
                               '--toggle-collect='+root,'--callgrind-out-file='+str(path),d/role,*map(str,case)]))
                    assert h==expected(case)
                    pid,ir,edges=read(path,['xatu_drain'] if scope=='whole' else [])
                    if scope=='whole':edge=edges['xatu_drain']
                    else:assert ir==edge,(kind,n,label,role,ir,edge)
                    row[role+'_'+scope]=ir
                    profiles.append(dict(kind=kind,n=n,operation=label,role=role,scope=scope,pid=pid,Ir=ir,edges=edges,digest=h))
            ratios.append(row)
    print(kind,len(ratios),flush=True)
with (out/'paired.tsv').open('w') as file:
    writer=csv.DictWriter(file,list(ratios[0]),delimiter='\t',lineterminator='\n')
    writer.writeheader();writer.writerows(ratios)
for name,data in [('controls',controls),('profiles',profiles),('reference',refs)]:
    (out/(name+'.json')).write_text(json.dumps(data)+'\n')
q=dict(compiler=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),fixture=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),
       rust=run([rustc,'--version']).strip(),cpp=run([cxx,'--version']).splitlines()[0],
       cells=len(ratios),profiles=len(profiles),matched_edges=len(profiles)//2,controls=len(controls),reference=len(refs))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
print(q)
