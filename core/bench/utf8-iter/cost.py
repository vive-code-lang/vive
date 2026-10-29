"""Compare full construction and emitted iteration over the same validated text and output."""
from collections import deque
from functools import cache
from itertools import product
from pathlib import Path
import csv
import json
import os
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
sys.path.insert(0,str(core/'bench/owned-vector'))
from scoped_ir import read

def run(args):
    proc=sp.run(args,text=True,capture_output=True,env=os.environ|{'LD_BIND_NOW':'1'})
    if proc.returncode:raise RuntimeError((list(map(str,args)),proc.returncode,proc.stdout[-300:],proc.stderr[-1200:]))
    return proc.stdout

@cache
def records(n,shape,family):
    unit='A¢B🙂星éCDE'.encode()
    raw=unit*(n//len(unit))+b'A'*(n%len(unit)) if shape else b'A'*n
    if family==2:return [(2**64-1,b) for b in raw]
    pos=0;items=[]
    for c in raw.decode():
        items.append((pos if family==0 else 2**64-1,ord(c)))
        pos+=len(c.encode())
    return items

def expected(n,shape,style,family):
    remaining=deque(records(n,shape,family))
    h=17+len(remaining);mask=2**64-1;i=0
    while remaining:
        back=style==1 if style<2 else (i+style)&1
        index,value=remaining.pop() if back else remaining.popleft()
        for octet in index.to_bytes(8,'little')+value.to_bytes(8,'little'):
            h=(h*33+octet)&mask
        i+=1
    return h

cc,cxx='/usr/bin/clang-18','/usr/bin/clang++-18'
flags=['-O3','-march=x86-64-v3'];rustc=os.environ['RUSTC']
rust=run([rustc,'--version']).strip();assert rust.startswith('rustc 1.88.0 ')
source=here/'client.vive';bins=issuer/'.lake/build/bin'
unit=run([bins/'nativeC','export',source,'iterate','vive_iterate'])
for name in ('char_stream','byte_stream'):
    symbol=run(['lean','--run',core/'bench/slice-match/query-only/Worker.lean',source,'iterate',name]).strip()
    decl='static inline bool '+symbol+'('
    assert unit.count(decl)==2
    unit=unit.replace(decl,'__attribute__((noinline)) bool '+name+'(').replace(symbol+'(',name+'(')
(out/'unit.c').write_text(unit)
run([cc,*flags,'-std=c11','-c',here/'cost.c','-o',out/'main.o'])
run([cc,*flags,'-std=c11','-I',issuer/'runtime',out/'unit.c',out/'main.o','-o',out/'vive'])
run([cxx,*flags,'-std=c++20','-stdlib=libstdc++',here/'cost.cpp',out/'main.o','-o',out/'icu'])
run([rustc,'--edition=2021','--crate-type=staticlib','-C','opt-level=3','-C','target-cpu=x86-64-v3',
     '-C','panic=abort',here/'cost.rs','-o',out/'stock.a'])
run([cc,out/'main.o',out/'stock.a','-ldl','-lm','-lpthread','-o',out/'rust'])
controls=[];profiles=[];rows=[]
for n,shape,style,family in product((0,16,4096,65536),range(2),range(3),range(3)):
    args=list(map(str,(n,shape,style,family)));gold=expected(n,shape,style,family)
    row=dict(n=n,input=('ascii','mixed')[shape],direction=('forward','reverse','alternate')[style],
             iterator=('char_indices','chars','bytes')[family])
    region='byte_stream' if family==2 else 'char_stream'
    for role in ('vive','rust','icu'):
        exe=out/role
        assert int(run([exe,*args]))==gold
        controls.append([role,n,shape,style,family,gold])
        if n<4096:continue
        for scope,symbol in [('whole','vive_iterate'),('iteration',region)]:
            path=out/f'{role}-{n}-{shape}-{style}-{family}-{scope}.callgrind'
            assert int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+symbol,
                            '--callgrind-out-file='+str(path),exe,*args]))==gold
            pid,total,edges=read(path,[region] if scope=='whole' else [])
            if scope=='whole':edge=edges[region]
            else:assert total==edge
            row[role+'_'+scope]=total
            profiles.append([pid,role,n,shape,style,family,scope,total,gold])
    if n>=4096:rows.append(row)
with (out/'paired.tsv').open('w') as f:
    writer=csv.DictWriter(f,rows[0],delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(rows)
for name,data in [('controls',controls),('profiles',profiles)]:
    (out/(name+'.json')).write_text(json.dumps(data)+'\n')
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=rust,clang=run([cc,'--version']).splitlines()[0],icu=run(['pkg-config','--modversion','icu-uc']).strip(),
       cells=len(rows),profiles=len(profiles),controls=len(controls))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
