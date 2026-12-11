"""Replay Rust's real self-extension, partial Clone panics, and each native allocation refusal."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_word_images

issuer,out = map(Path,sys.argv[1:])
out.mkdir()
maximum=(1<<64)-1

def run(argv,input=None):
    p=subprocess.run(argv,input=input,capture_output=True,text=True)
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-180:],p.stderr[-1600:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows)

def histories():
    for n in (0,1,4,7,16,17):
        for cap in sorted({n,2*n+3}):
            indices=sorted({0,1,n//2,n,n+1,maximum})
            for first,stop in product(indices,repeat=2):
                for interrupt in sorted({0,1,2,max(1,stop-first) if stop<=n and first<=stop else 1}):
                    yield n,cap,first,stop,interrupt

def model(case,denied):
    n,cap,first,stop,interrupt=case
    live={}
    attempts=0
    def request(tag=None):
        nonlocal attempts
        idx=attempts;attempts+=1
        if idx==denied:return False
        if tag is not None:live[idx]=tag
        return True
    def finished(phase,calls,items):
        return True,(len(items)<<32)|(calls<<3)|phase,items,attempts,live
    if cap and not request():return False,maximum,[],attempts,live
    for i in range(n):
        if not request(i):return False,maximum,[],attempts,live
    items=list(range(n))
    if stop>n or first>stop:return finished(3,0,items)
    if n+stop-first>cap and not request():return finished(3,0,items)
    calls=0
    for i in range(first,stop):
        calls+=1
        tag=50000+(calls<<7)+i
        if calls==interrupt or not request(tag):return finished(2,calls,items)
        items.append(tag)
    return finished(1,calls,items)

def unpack(line):
    hdr,end=line.split("|")
    ok,result,attempts,*events=hdr.split()
    releases=[tuple(map(int,x.split(":"))) for x in events]
    assert len(dict(releases))==len(releases)
    return bool(int(ok)),int(result),list(map(int,end.split())),int(attempts),releases

src=here/"owners.vive"
rustc=os.environ["RUSTC"]
rust=run([rustc,"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([rustc,"--edition=2021","-O",here/"stock.rs","-o",out/"stock"])
cases=list(histories())
stock=run([out/"stock"],tape(cases));(out/"stock.tsv").write_text(stock)
bins=issuer/".lake/build/bin"
checked=run([bins/"vive","check",src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",src,"within","vive_within"]))
for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,here/"native.c","-o",out/name])
normal=tape([(*c,-1) for c in cases])
native=run([out/"release"],normal)
assert run([out/"sanitized"],normal)==native
(out/"normal.tsv").write_text(native)
denies,refs=[],[]
panics=releases=invalid=partial=observed=0
for c,line,oracle in zip(cases,native.splitlines(),stock.splitlines(),strict=True):
    n,cap,first,stop,interrupt=c
    ok,result,items,attempts,events=unpack(line)
    assert (ok,result,items,attempts,dict(events))==model(c,-1),(c,line)
    ids,drops=oracle.split("|");word,*rust_items=map(int,ids.split())
    assert result==word and items==rust_items and [tag for _,tag in events]==list(map(int,drops.split())),(c,line,oracle)
    panics+=(result&7)==2;partial+=(result&7)==2 and len(items)>n
    invalid+=(result&7)==3;releases+=len(events);observed+=(result>>3)&((1<<29)-1)
    if n in (1,7,17) and first in (0,n//2) and stop in (n//2,n,n+1) and interrupt in (0,2):
        denies.extend((*c,i) for i in range(attempts))
    if n in (0,4,7) and cap==n and first in (0,n//2,n) and stop in (0,n//2,n,n+1) and interrupt in (0,2):
        refs.append((c, result, items))
bad=run([out/"release"],tape(denies))
assert run([out/"sanitized"],tape(denies))==bad
(out/"denied.tsv").write_text(bad)
for case,line in zip(denies,bad.splitlines(),strict=True):
    ok,result,items,attempts,events=unpack(line)
    assert (ok,result,items,attempts,dict(events))==model(case[:-1],case[-1]),(case,line)
    releases+=len(events)
count = check_word_images(issuer, src, "within", out, refs, fuel=1_000_000)
reference = f"{count} exact Reference range extensions with balanced owners"
q=dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
       checked=checked,rust=rust,normal=len(cases),invalid=invalid,clone_panics=panics,partial=partial,
       original_clone_reads=observed,denied=len(denies),releases=releases,reference=reference)
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
print(q,flush=True)
