"""Measure repeated words and caller-supplied deep clones against ordinary Clang++."""
from itertools import chain, islice
from pathlib import Path
import csv
import json
import os
import re
import subprocess as sp
import sys

issuer,out=map(Path,sys.argv[1:]);out.mkdir()
here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0,str(core/'bench/owned-vector'))
from scoped_ir import read
bins=issuer/'.lake/build/bin'
flags=['-O3','-march=x86-64-v3']
cc,cxx='/usr/bin/clang-18','/usr/bin/clang++-18'
mask=2**64-1
worker=core/'bench/slice-match/query-only/Worker.lean'

def run(args):
    p=sp.run(args,text=True,capture_output=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-2000:]))
    return p.stdout

def cases(kind,n):
    if kind=='words':
        return [('direct',(n,0,n,1,1)),('repeat-four',(n,n//4,n-n//4,4,0)),
                ('repeat-zero',(n,0,n,0,0)),('empty',(n,n,n,4,0))]
    # The clone region begins after the destination has reserved all required slots.
    return [('fresh',(n,0,n,0,0,n,0,0)),('extend',(n,n//4,n,1,32,n,0,0)),
            ('early-one',(n,0,n,1,32,1,0,0)),('empty',(n,n,n,0,0,n,0,0))]

def gold(kind,args):
    n,first,stop,*rest=args
    if kind=='words':
        copies,one=rest
        items=list(range(first+7,stop+7))*(1 if one else copies)
    else:
        extend,prefix,limit,_,_=rest
        items=list(chain(range(64,64+(prefix if extend else 0)),islice(range(first,stop),limit)))
    h=len(items)
    for v in reversed(items):h=(h*33+v)&mask
    return h

checks=[];refs=[];profiles=[];rows=[]
for kind,operation,region in [('words','slice_repeat_word','vive_repeat_region'),('owners','collect','vive_clone_region')]:
    d=out/kind;d.mkdir()
    nargs=5 if kind=='words' else 8
    decl=','.join(['uint64_t']*nargs+['uint64_t*'])
    passed=','.join(f'a[{i}]' for i in range(nargs))
    driver=d/'driver.c';driver.write_text(f'''#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_clone_cost({decl});
int main(int argc,char**argv) {{
    if(argc!={nargs+1}) return 2;
    uint64_t a[{nargs}], h=0;
    for(int i=0;i<{nargs};++i) a[i]=strtoull(argv[i+1],NULL,10);
    if(!vive_clone_cost({passed},&h)) return 1;
    printf("%" PRIu64 "\\n",h); return 0;
}}
''')
    run([cc,*flags,'-std=c11','-c',driver,'-o',d/'driver.o'])
    src=here/(kind+'.vive')
    (d/'check.stdout').write_text(run([bins/'vive','check',src]))
    unit=run([bins/'nativeC','export',src,kind,'vive_clone_cost'])
    (d/'pristine.c').write_text(unit)
    orig=run(['lean','--run',worker,src,kind,operation]).strip()
    outlined,count=re.subn(r'\b'+orig+r'\(',region+'(',unit);assert count>=3
    outlined,count=re.subn(r'static inline (bool|int) '+region+r'\(',r'__attribute__((noinline)) \1 '+region+'(',outlined)
    assert count==2
    (d/'outlined.c').write_text(outlined)
    for role,source in [('pristine',d/'pristine.c'),('vive',d/'outlined.c'),('clang',here/'cost.cpp')]:
        compiler=cxx if role=='clang' else cc
        opts=['-std=c++20','-stdlib=libstdc++'] if role=='clang' else ['-std=c11','-I',issuer/'runtime']
        if role=='clang' and kind=='words':opts+=['-DWORDS']
        run([compiler,*flags,*opts,'-c',source,'-o',d/(role+'.o')])
        run([compiler,d/(role+'.o'),d/'driver.o','-lm','-ldl','-pthread','-o',d/role])
        for n in (0,1,7,4096,65536):
            for label,case in cases(kind,n):
                actual=int(run([d/role,*map(str,case)]))
                assert actual==gold(kind,case),(kind,role,label,case,actual)
                checks.append((kind,role,label,case,actual))
    for n in (0,7):
        for label,case in cases(kind,n):
            actual=json.loads(run([bins/'nativeC','reference',src,kind,*map(str,case),'--fuel','3500000']))
            assert actual==dict(status='ok',result=gold(kind,case));refs.append((kind,label,case,actual))
    for n in (4096,65536):
        for label,case in cases(kind,n):
            row=dict(kind=kind,n=n,operation=label)
            for role in ('vive','clang'):
                for scope,symbol in [('whole','vive_clone_cost'),('region',region)]:
                    dump=d/f'{role}-{label}-{n}-{scope}.callgrind'
                    cmd=['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+symbol,
                         '--callgrind-out-file='+str(dump),d/role,*map(str,case)]
                    p=sp.run(cmd,env=os.environ|{'LD_BIND_NOW':'1'},text=True,capture_output=True)
                    assert p.returncode==0 and int(p.stdout)==gold(kind,case),(cmd,p.stderr)
                    pid,total,edges=read(dump,(region,) if scope=='whole' else ())
                    if scope=='whole': edge=edges[region]
                    else:assert edge==total,(kind,case,role,edge,total)
                    row[role+'_'+scope]=total
                    profiles.append(dict(pid=pid,kind=kind,role=role,case=case,scope=scope,edges=edges,Ir=total))
            rows.append(row)
    print(kind,len(profiles),'profiles',flush=True)
with (out/'paired.tsv').open('w') as f:
    w=csv.DictWriter(f,list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
for name,data in [('checks',checks),('reference',refs),('profiles',profiles)]:
    (out/(name+'.json')).write_text(json.dumps(data)+'\n')
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       cells=len(rows),profiles=len(profiles),matched_edges=len(profiles)//2,checks=len(checks),reference=len(refs))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
