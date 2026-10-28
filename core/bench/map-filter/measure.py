"""Profile the actual filter root and its isolated ordinary-library or Clang++ operation on identical inputs."""
from functools import cache
from itertools import product
from pathlib import Path
import csv
import json
import os
import re
import subprocess as sp
import sys

core, issuer, out=map(Path,sys.argv[1:]);out.mkdir()
sys.path.insert(0,str(core/'bench/map-filter'))
from client import HERE,trace
sys.path.insert(0,str(core/'bench/owned-vector'))
from scoped_ir import read
cc='/usr/bin/clang-18';cxx='/usr/bin/clang++-18';flags=['-O3','-march=x86-64-v3'];mask=(1<<64)-1
bins=issuer/'.lake/build/bin';worker=core/'bench/slice-match/query-only/Worker.lean'
cases=list(product((4096,65536),(0,1),range(6)))
controls=list(product((0,1,7,19,4096),(0,1),range(6)))+[(65536,s,m) for s,m in product((0,1),range(6))]
def run(*argv):
    p=sp.run(argv,text=True,capture_output=True)
    if p.returncode:raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-2000:]))
    return p.stdout
@cache
def gold(n,sparse,mode):
    visited=min(n,1) if mode==3 else 0 if mode==5 else n
    erased=(n+1)//2 if mode in (1,4) else n if mode==2 else visited if mode==3 else 0
    total=sum(i+(i^256) for i in range(n))+(17*visited if mode==4 else 0)
    return ((((7*33+visited)*33+erased)*33+total)*33+n-erased)&mask

driver=out/'driver.c';driver.write_text('''#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_map_cost(uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char**argv) {
    uint64_t value=0;
    if(argc!=4 || !vive_map_cost(strtoull(argv[1],0,10),strtoull(argv[2],0,10),strtoull(argv[3],0,10),&value))return 1;
    printf("%"PRIu64"\\n",value);return 0;
}
''')
run(cc,*flags,'-std=c11','-c',driver,'-o',out/'driver.o')
records=[];rows=[];checks=[];refs=[]
for kind in ('word','owner'):
    d=out/kind;d.mkdir();src=trace(d,kind,cost=True)
    (d/'checked.stdout').write_text(run(bins/'vive','check',src))
    unit=run(bins/'nativeC','export',src,'filter_cost','vive_map_cost')
    name=run('lean','--run',worker,src,'filter_cost','filter_region').strip()
    (d/'pristine.c').write_text(unit)
    edited,count=re.subn(r'\b'+name+r'\(', 'xatu_map_filter_region(',unit)
    assert count>=3
    edited,count=re.subn(r'static inline (bool|int) xatu_map_filter_region\(',r'__attribute__((noinline)) \1 xatu_map_filter_region(',edited)
    assert count==2
    (d/'outlined.c').write_text(edited)
    for role,source,link in [('pristine',d/'pristine.c',cc),('vive',d/'outlined.c',cc),('clang',HERE/'cost.cpp',cxx)]:
        opts=['-std=c++20','-stdlib=libstdc++'] if role=='clang' else ['-std=c11','-I',issuer/'runtime']
        obj=d/(role+'.o');exe=d/role
        run(link,*flags,*opts,*(['-DOWNED'] if role=='clang' and kind=='owner' else []),'-c',source,'-o',obj)
        run(link,obj,out/'driver.o','-pthread','-ldl','-lm','-o',exe)
        outputs=[]
        for n,sparse,mode in controls:
            result=run(exe,str(n),str(mode),str(sparse))
            assert int(result)==gold(n,sparse,mode),(kind,role,n,sparse,mode,result,gold(n,sparse,mode))
            outputs.append(result.strip());checks.append((kind,role,n,sparse,mode,result.strip()))
        (d/(role+'.tsv')).write_text('\n'.join(outputs)+'\n')
    for n,sparse,mode in product((0,1,7),(0,1),range(6)):
        row=json.loads(run(bins/'nativeC','reference',src,'filter_cost',str(n),str(mode),str(sparse),'--fuel','6500000'))
        assert row==dict(status='ok',result=gold(n,sparse,mode));refs.append((kind,n,sparse,mode,row))
    for n,sparse,mode in cases:
        costs={}
        for role in ('vive','clang'):
            found=None
            for scope,sym in [('whole','vive_map_cost'),('filter','xatu_map_filter_region')]:
                dump=d/f'{role}-{n}-{sparse}-{mode}-{scope}.cg'
                p=sp.run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+sym,
                          '--callgrind-out-file='+str(dump),d/role,str(n),str(mode),str(sparse)],
                         env=os.environ|{'LD_BIND_NOW':'1'},text=True,capture_output=True)
                assert p.returncode==0 and int(p.stdout)==gold(n,sparse,mode),(p.returncode,p.stderr)
                pid,total,edges=read(dump,('xatu_map_filter_region',) if scope=='whole' else ())
                records.append(dict(kind=kind,role=role,n=n,sparse=sparse,mode=mode,scope=scope,pid=pid,Ir=total,edges=edges,digest=int(p.stdout)))
                if scope=='whole':found=edges['xatu_map_filter_region']
                else:assert found==total,(kind,n,sparse,mode,role,found,total)
                costs[role+'/'+scope]=total
        rows.append((kind,n,sparse,mode,costs['vive/filter'],costs['clang/filter'],costs['vive/whole'],costs['clang/whole']))
    print(kind,'profiles',len(records),'controls',len(checks),flush=True)
with (out/'paired.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('kind','n','sparse','mode','vive_filter_Ir','clang_filter_Ir','vive_whole_Ir','clang_whole_Ir'));w.writerows(rows)
for name,value in [('profiles',records),('checks',checks),('reference',refs)]:
    (out/(name+'.json')).write_text(json.dumps(value)+'\n')
q=dict(source=run('git','-C',core,'rev-parse','HEAD').strip(),issuer=run('git','-C',issuer,'rev-parse','HEAD').strip(),cells=len(rows),
       real_profiles=len(records),edge_isolated_matches=len(records)//2,digest_controls=len(checks),reference=len(refs))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
