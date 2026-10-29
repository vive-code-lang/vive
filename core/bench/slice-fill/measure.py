"""Compare the operation, callee edge and whole call with real native Rust and C++."""
from functools import cache
from pathlib import Path
import csv
import json
import os
import re
import subprocess as sp
import sys
from model import model, maximum

HERE=Path(__file__).resolve().parent;CORE=HERE.parents[1]
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
sys.path.insert(0,str(CORE/'bench/owned-vector'))
from scoped_ir import read
bins=issuer/'.lake/build/bin'
cc,cxx='/usr/bin/clang-18','/usr/bin/clang++-18'
rustc=os.environ.get('RUSTC','rustc')
flags=['-O3','-march=x86-64-v3']
def run(argv):
    p=sp.run(argv,text=True,capture_output=True,env=os.environ|{'LD_BIND_NOW':'1'})
    if p.returncode:raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1500:]))
    return p.stdout

driver=out/'driver.c'
driver.write_text("""#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef WORDS
extern bool vive_fill(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
#else
extern bool vive_fill(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
#endif
int main(int argc,char** argv) {
    if(argc!=6)return 2;
    uint64_t a[5],h=0;
    for(int i=0;i<5;++i)a[i]=strtoull(argv[i+1],NULL,10);
#ifdef WORDS
    if(!vive_fill(a[0],a[1],a[2],a[3],&h))return 1;
#else
    if(!vive_fill(a[0],a[1],a[2],a[3],a[4],&h))return 1;
#endif
    printf("%"PRIu64"\\n",h);
}""")
def cases(n,word):
    lo=n//4;hi=n-lo
    if word:
        return [('all-zero',(n,0,n,0,0)),('all-pattern',(n,0,n,0x123456789abcdef,0)),
                ('middle',(n,lo,hi,19,0)),('empty',(n,lo,lo,19,0)),('refused',(n,0,n+1,19,0))]
    return [(label,(n,start,stop,mode,maximum)) for label,start,stop,mode in [
        ('generate',0,n,0),('clone-from-reuse',0,n,1),('clone-from-replace',0,n,2),
        ('generate-middle',lo,hi,0),('clone-middle',lo,hi,1),('empty-seed',lo,lo,1)]]
@cache
def expected(case,word):
    return model(case,word,-1)[1]

profiles=[];checks=[];refs=[];rows=[]
for word in (True,False):
    name='words' if word else 'owners';root='fill_words' if word else 'filled'
    d=out/name;d.mkdir();source=HERE/(name+'.vive')
    unit=run([bins/'nativeC','export',source,root,'vive_fill']);(d/'unit.c').write_text(unit)
    methods=[('slice_fill_words','xatu_fill_words')] if word else [('generated','xatu_fill_with'),('cloned','xatu_fill_clone')]
    for callee,symbol in methods:
        before=run(['lean','--run',CORE/'bench/slice-match/query-only/Worker.lean',source,root,callee]).strip()
        signature=r'static inline (bool|int) '+before+r'\('
        unit,number=re.subn(signature,lambda m:'__attribute__((noinline)) '+m[1]+' '+symbol+'(',unit)
        assert number==2
        unit=unit.replace(before+'(',symbol+'(')
    (d/'outlined.c').write_text(unit)
    common=['-DWORDS'] if word else []
    run([cc,*flags,'-std=c11',*common,'-c',driver,'-o',d/'driver.o'])
    run([cc,*flags,'-std=c11','-I',issuer/'runtime','-c',d/'outlined.c','-o',d/'vive.o'])
    run([cc,d/'vive.o',d/'driver.o','-o',d/'vive'])
    for variant in ('reuse',) if word else ('reuse','replace'):
        cxxopts=['-DREPLACING'] if variant=='replace' else []
        rustopts=['--cfg','words'] if word else (['--cfg','replacing'] if variant=='replace' else [])
        run([cxx,*flags,'-std=c++20','-stdlib=libstdc++',*common,*cxxopts,HERE/'cost.cpp',d/'driver.o','-o',d/('clang-'+variant)])
        lib=d/('rust-'+variant+'.a')
        run([rustc,'--edition=2021','--crate-type','staticlib','-C','opt-level=3','-C','target-cpu=x86-64-v3',
             '-C','panic=abort',*rustopts,HERE/'cost.rs','-o',lib])
        run([cc,d/'driver.o',lib,'-lpthread','-lm','-ldl','-o',d/('rust-'+variant)])
    def program(role,c):
        return d/(role if role=='vive' else role+('-replace' if not word and c[3]==2 else '-reuse'))
    for n in (0,1,7,32,4096,65536):
        for label,c in cases(n,word):
            for role in ('vive','clang','rust'):
                result=int(run([program(role,c),*map(str,c)]))
                assert result==expected(c,word),(name,role,label,c,result,expected(c,word))
                checks.append((name,role,label,c,result))
            if n in (0,7):
                ref=json.loads(run([bins/'nativeC','reference',source,root,*map(str,c[:4] if word else c),'--fuel','1000000']))
                assert ref==dict(status='ok',result=expected(c,word)),(c,ref)
                refs.append((name,label,c,ref))
    for n in (4096,65536):
        for label,c in cases(n,word):
            target='xatu_fill_words' if word else ('xatu_fill_with' if c[3]==0 else 'xatu_fill_clone')
            row=dict(kind=name,n=n,operation=label)
            for role in ('vive','clang','rust'):
                edge=None
                for scope,symbol in [('whole','vive_fill'),('region',target)]:
                    file=d/f'{role}-{n}-{label}-{scope}.callgrind'
                    result=int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+symbol,
                                    '--callgrind-out-file='+str(file),program(role,c),*map(str,c)]))
                    assert result==expected(c,word)
                    pid,ir,edges=read(file,[target] if scope=='whole' else [])
                    if scope=='whole':edge=edges[target]
                    else:assert ir==edge,(c,role,target,ir,edge)
                    row[role+'_'+scope]=ir
                    profiles.append(dict(kind=name,n=n,operation=label,role=role,scope=scope,pid=pid,Ir=ir,edges=edges,digest=result))
            rows.append(row)
    print(name,len(rows),flush=True)
with (out/'paired.tsv').open('w') as f:
    writer=csv.DictWriter(f,list(rows[0]),delimiter='\t',lineterminator='\n')
    writer.writeheader();writer.writerows(rows)
for name,data in [('controls',checks),('profiles',profiles),('reference',refs)]:
    (out/(name+'.json')).write_text(json.dumps(data)+'\n')
q=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=run([rustc,'--version']).strip(),cells=len(rows),profiles=len(profiles),matched_edges=len(profiles)//2,
       controls=len(checks),reference=len(refs))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
