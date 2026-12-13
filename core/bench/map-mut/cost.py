"""Measure the exact mutable visit independently from constructing and disposing each hash table."""
from itertools import product
from pathlib import Path
import csv
import json
import os
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
core=here.parents[1]
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
sys.path.insert(0, str(core/'bench'))
from host_oracle import export_workers, outline_worker
sys.path.insert(0,str(core/'bench/owned-vector'))
from scoped_ir import read
def run(args):
    proc=sp.run(args,capture_output=True,text=True,env=os.environ|{'LD_BIND_NOW':'1'})
    if proc.returncode:raise RuntimeError((list(map(str,args)),proc.returncode,proc.stdout[-400:],proc.stderr[-1400:]))
    return proc.stdout
cc,cxx='/usr/bin/clang-18','/usr/bin/clang++-18'
rustc=os.environ['RUSTC'];rust=run([rustc,'--version']).strip()
assert rust.startswith('rustc 1.88.0 ')
flags=['-O3','-march=x86-64-v3']
run([cc,*flags,'-std=c11','-c',here/'cost.c','-o',out/'main.o'])
profiles=[];controls=[];rows=[]
for kind in ('word','owner'):
    d=out/kind;d.mkdir()
    src = here / f'{kind}.vive'
    unit, symbols = export_workers(issuer, src, 'edited', 'vive_edited', ['edit_keys', 'edit_values'])
    for name, symbol in symbols.items():
        unit = outline_worker(unit, symbol, name)
    (d/'unit.c').write_text(unit)
    run([cc,*flags,'-std=c11','-I',issuer/'runtime',d/'unit.c',out/'main.o','-o',d/'vive'])
    run([cxx,*flags,'-std=c++20','-stdlib=libstdc++',*(['-DOWNED'] if kind=='owner' else []),
         here/'cost.cpp',out/'main.o','-o',d/'cpp'])
    run([rustc,'--edition=2021','--crate-type=staticlib','-C','opt-level=3','-C','target-cpu=x86-64-v3',
         '-C','panic=abort',*(['--cfg','owned_items'] if kind=='owner' else []),here/'cost.rs','-o',d/'stock.a'])
    run([cc,out/'main.o',d/'stock.a','-ldl','-lm','-lpthread','-o',d/'rust'])
    for n,mode,policy,sparse in product((0,7,4096,65536),range(2),range(4),range(2)):
        args=list(map(str,(n,mode,policy,sparse)))
        seen=min(n,16) if policy==3 else n
        digest=(seen*33+n)*33+(1 if policy==3 else policy)
        row=dict(kind=kind,n=n,method=('iter_mut','values_mut')[mode],operation=('inspect','edit','replace','first16')[policy],sparse=sparse)
        region=('edit_keys','edit_values')[mode]
        for role in ('vive','rust','cpp'):
            exe=d/role;assert int(run([exe,*args]))==digest
            controls.append([kind,role,n,mode,policy,sparse,digest])
            if n<4096:continue
            for scope,name in [('whole','vive_edited'),('mutation',region)]:
                path=d/f'{role}-{n}-{mode}-{policy}-{sparse}-{scope}.callgrind'
                assert int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+name,
                                '--callgrind-out-file='+str(path),exe,*args]))==digest
                pid,total,edges=read(path,[region] if scope=='whole' else [])
                if scope=='whole':edge=edges[region]
                else:assert total==edge
                row[role+'_'+scope]=total
                profiles.append([pid,kind,role,n,mode,policy,sparse,scope,total,digest])
        if n>=4096:rows.append(row)
    print(kind,len(controls),len(profiles),flush=True)
with (out/'paired.tsv').open('w') as f:
    w=csv.DictWriter(f,rows[0],delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
for name,data in [('controls',controls),('profiles',profiles)]:
    (out/(name+'.json')).write_text(json.dumps(data)+'\n')
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=rust,clang=run([cxx,'--version']).splitlines()[0],cells=len(rows),profiles=len(profiles),controls=len(controls))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
