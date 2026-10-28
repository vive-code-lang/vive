"""Profile the same retention region separately from deque construction and destruction."""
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
extern bool vive_retained(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
    if(argc!=7)return 2;
    uint64_t x[6],h=0;
    for(int i=0;i<6;++i)x[i]=strtoull(argv[i+1],NULL,10);
    if(!vive_retained(x[0],x[1],x[2],x[3],x[4],x[5],&h))return 1;
    printf("%" PRIu64 "\\n",h);
}''')
flags=['-O3','-march=x86-64-v3']
run([cc,*flags,'-c',driver,'-o',out/'main.o'])
def cases(n):
    return [('keep-all', (n,n,n//3,n,0,0)),('remove-all',(n,n,n//3,n,1,0)),
            ('alternating',(n,n,n//3,n,2,0)),('early-close',(n,n,n//3,n//4,2,0)),
            ('mutate',(n,n,n//3,n,2,1)),('replace',(n,n,n//3,n,2,2))]
def expected(case):
    _,n,front,limit,pred,mode=case
    mask=2**64-1;h=11
    ring=[*range(front-1,-1,-1),*range(front,n)];kept=[]
    for j,i in enumerate(ring):
        tag=i&3
        if j<limit:
            h=(33*h+tag)&mask
            if mode:tag^=1
            if not (True,False,tag%2==0,tag!=1)[pred]:continue
        kept.append((i,tag))
    h=(33*h+min(n,limit))&mask;h=(33*h+len(kept))&mask
    for i,tag in kept:
        h=(33*h+i)&mask;h=(33*h+tag)&mask
    return h

controls=[];profiles=[];refs=[];ratios=[]
for kind in ('word','owner'):
    d=out/kind;d.mkdir();source=make(d,kind)
    unit=run([bins/'nativeC','export',source,'retained','vive_retained'])
    (d/'unit.c').write_text(unit)
    name=run(['lean','--run',CORE/'bench/slice-match/query-only/Worker.lean',source,'retained','filter_trace']).strip()
    before='static inline bool '+name+'('
    assert unit.count(before)==2
    (d/'outlined.c').write_text(unit.replace(before,'__attribute__((noinline)) bool xatu_filter(').replace(name+'(','xatu_filter('))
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
            ref=json.loads(run([bins/'nativeC','reference',source,'retained',*map(str,case),'--fuel','1000000']))
            assert ref==dict(status='ok',result=expected(case))
            refs.append((kind,label,case,ref))
    for n in (4096,65536):
        for label,case in cases(n):
            row=dict(kind=kind,n=n,operation=label)
            for role in ('vive','clang','rust'):
                edge=None
                for scope,root in [('whole','vive_retained'),('region','xatu_filter')]:
                    path=d/f'{role}-{n}-{label}-{scope}.callgrind'
                    h=int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no',
                               '--toggle-collect='+root,'--callgrind-out-file='+str(path),d/role,*map(str,case)]))
                    assert h==expected(case)
                    pid,ir,edges=read(path,['xatu_filter'] if scope=='whole' else [])
                    if scope=='whole':edge=edges['xatu_filter']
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
