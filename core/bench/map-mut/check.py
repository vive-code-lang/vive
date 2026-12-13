"""Compare full and partial Rust mutable traversals without assuming hash iteration order."""
from collections import Counter
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

here = Path(__file__).resolve().parent

core=here.parents[1]
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_word_images

issuer,out=map(Path,sys.argv[1:]);out.mkdir()
def run(args,data=None):
    proc=sp.run(args,input=data,text=True,capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str,args)),proc.returncode,proc.stdout[-400:],proc.stderr[-1500:]))
    return proc.stdout
def tape(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)
missing=2**64-1
cases=sorted({(cap,n,salt,limit,mode,change)
              for n in (0,1,3,8,17,31)
              for cap,salt,limit,mode,change in product({0,n,64},(0,1,11,31),{0,1,3,n,n+1},range(2),range(3))} |
             {(4*n,n,11,limit,mode,change) for n in (63,64,65,127,128,129)
              for limit,mode,change in product((n-2,n+1),range(2),(1,2))})
rustc=os.environ['RUSTC'];rust=run([rustc,'--version']).strip()
assert rust.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',here/'stock.rs','-o',out/'stock'])
stock=run([out/'stock'],tape(cases))
(out/'rust.tsv').write_text(stock)
def verify(c,visited,values):
    _,n,_,limit,_,change=c
    assert len(visited)==len(set(visited))==min(n,limit) and set(visited)<=set(range(n))
    assert values==[i^(512 if change and i in visited else 256) for i in range(n)]
def parse(line):
    header,image=line.split('|')
    ok,seen,attempts,*events=header.split()
    return int(ok),int(seen),int(attempts),[tuple(map(int,e.split(','))) for e in events],list(map(int,image.split()))
oracle={}
for c,line in zip(cases,stock.splitlines(),strict=True):
    order,final=line.split('|');count,*visited=map(int,order.split());values=list(map(int,final.split()))
    assert count==len(visited);verify(c,visited,values);oracle[c]=(visited,values)
bins=issuer/'.lake/build/bin';cc=os.environ.get('CC','clang-18')
results={}
for kind in ('word','owner'):
    d=out/kind;d.mkdir()
    source = here / f'{kind}.vive'
    checked=run([bins/'vive','check',source]).strip()
    (d/'unit.c').write_text(run([bins/'nativeC','export',source,'edited','vive_edited']))
    for role,flags in [('release',['-O3']),('sanitized',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        run([cc,*flags,'-std=c11','-I',issuer/'runtime','-I',d,here/'native.c','-o',d/role])
    normal=[(*c,-1) for c in cases];denied=[]
    native=run([d/'release'],tape(normal));(d/'normal.tsv').write_text(native)
    releases=order_differences=0
    refs = []
    for i,(c,line) in enumerate(zip(cases,native.splitlines(),strict=True)):
        _,n,salt,limit,_,change=c
        ok,seen,attempts,events,image=parse(line);assert ok and len(image)==2*n
        visited=image[:seen];values=image[n:]
        assert image[seen:n]==[missing]*(n-seen);verify(c,visited,values)
        rust_order,rust_values=oracle[c]
        if not seen or seen==n:assert values==rust_values
        order_differences+=visited!=rust_order
        if kind=='owner':
            heads=[(j<<6)|salt for j in range(n)]+values+[j^256 for j in visited if change==2]
            assert all(size==16 for _,size,_ in events)
            assert Counter(value for _,_,value in events)==Counter(heads)
        else:assert not events
        assert len(events)==len({a for a,_,_ in events});releases+=len(events)
        if i%127==0:
            refs.append((c, seen, image))
        if n in (1,8) and salt==11 and limit in (1,n) and c[0] in (0,64):
            denied.extend((*c,deny) for deny in range(attempts))
    full=run([d/'sanitized'],tape(normal+denied))
    original=full.splitlines()
    assert original[:len(normal)]==native.splitlines()
    for line in original[len(normal):]:
        ok,seen,_,events,_=parse(line)
        assert not ok and seen==missing and len(events)==len({a for a,_,_ in events})
        releases+=len(events)
    (d/'denied.tsv').write_text('\n'.join(original[len(normal):])+'\n')
    count = check_word_images(issuer, source, "edited", d, refs, fuel=1_000_000)
    ref = f"{count} reference outcomes with exact visit order and final payloads"
    results[kind]=dict(checked=checked,normal=len(normal),denials=len(denied),releases=releases,
                       order_differences=order_differences,reference=ref)
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=rust,cases=len(cases),kinds=results)
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
