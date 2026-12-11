"""Compare native resize against Rust's real clone, generator, unwind and final sequence."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

from client import fixture

here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_word_images

issuer,out=map(Path,sys.argv[1:])
out.mkdir()
maximum=(1<<64)-1
def run(args,stdin=None):
    p=subprocess.run(args,input=stdin,text=True,capture_output=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stdout[-300:],p.stderr[-1600:]))
    return p.stdout
def tape(rows):
    return "".join(" ".join(map(str,c))+"\n" for c in rows)
def capacity(n):return 1<<(n-1).bit_length() if n else 0
def histories(kind):
    for n in (0,1,4,7,16,17):
        for cap in sorted({capacity(n),max(8,2*capacity(n))}):
            pivots=sorted({0,1 if n else 0,n//2,n}) if kind=="deque" else [0]
            for pivot,target in product(pivots,sorted({0,max(0,n-1),n,n+1,n+4,2*n+1})):
                for stop,method in product(sorted({0,1,2,4,max(1,target-n)}),range(2)):
                    yield (n,cap,pivot,target,stop,method)
    for method in (0,1):yield (1,4,0,maximum,0,method)

def model(c,deny):
    n,cap,pivot,target,stop,method=c
    attempts=0;allocated={}
    def request(tag=None):
        nonlocal attempts
        index=attempts;attempts+=1
        if index==deny:return False
        if tag is not None:allocated[index]=tag
        return True
    def outcome(items,phase,calls=0):
        return True,(len(items)<<32)|(calls<<3)|phase,items,attempts,allocated
    def build_failure():return False,maximum,[],attempts,allocated
    if cap and not request():return build_failure()
    for pos in [*reversed(range(pivot)),*range(pivot,n)]:
        if not request(pos):return build_failure()
    items=list(range(n))
    if method==0 and not request(60000):return outcome(items,4)
    if target<=n:return outcome(items[:target],1)
    if target==maximum:return outcome(items,3)
    if target>cap and not request():return outcome(items,3)
    calls=0
    for _ in range(target-n-(method==0)):
        calls+=1
        tag=(50000 if method else 60000)+calls
        if calls==stop or not request(tag):return outcome(items,2,calls)
        items.append(tag)
    if method==0:items.append(60000)
    return outcome(items,1,calls)
def verify(c,deny,line):
    hdr,raw=line.split("|")
    ok,result,attempts,*obs=hdr.split()
    events=[tuple(map(int,entry.split(","))) for entry in obs]
    assert len(events)==len({index for index,_,_ in events}) and all(width==16 for _,width,_ in events)
    tags=list(map(int,raw.split()))
    got=(bool(int(ok)),int(result),tags,int(attempts),{index:tag for index,_,tag in events})
    expected=model(c,deny)
    assert got==expected,(c,deny,got,expected)
    return int(result),tags,[tag for _,_,tag in events],int(attempts)
rustc=os.environ["RUSTC"];rust=run([rustc,"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
results={}
for kind in ("vector","deque"):
    d=out/kind;d.mkdir()
    src=fixture(d,kind)
    cases=list(histories(kind))
    run([rustc,"--edition=2021","-O",*(["--cfg","ring"] if kind=="deque" else []),here/"stock.rs","-o",d/"stock"])
    oracle=run([d/"stock"],tape(cases));(d/"stock.tsv").write_text(oracle)
    bins=issuer/".lake/build/bin"
    checked=run([bins/"vive","check",src]).strip()
    (d/"unit.c").write_text(run([bins/"nativeC","export",src,"resize_trace","vive_resize"]))
    for name,flags in [("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
        run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",d,here/"native.c","-o",d/name])
    normal=[(*c,-1) for c in cases]
    native=run([d/"release"],tape(normal));(d/"normal.tsv").write_text(native)
    assert run([d/"sanitized"],tape(normal))==native
    denied=[];releases=orders=panics=seed_moves=0
    refs = []
    for c,line,stock in zip(cases,native.splitlines(),oracle.splitlines(),strict=True):
        n,cap,pivot,target,stop,method=c
        result,tags,events,count=verify(c,-1,line)
        prefix,drops=stock.split("|");exp,*items=map(int,prefix.split());dropped=list(map(int,drops.split()))
        assert result==exp and tags==items and sorted(events)==sorted(dropped),(c,line,stock)
        orders+=events!=dropped;releases+=len(events)
        panics+=(result&7)==2
        seed_moves+=method==0 and target>n and (result&7)==1
        if n in (1,7,17) and cap==capacity(n) and pivot in (0,n//2) and stop==0 and target in (0,n+1,n+4,2*n+1):
            denied.extend((*c,i) for i in range(count))
        if n in (0,4,7) and cap==capacity(n) and pivot in (0,n//2) and target in (0,n,n+1,n+4) and stop in (0,2):
            refs.append((c, result, tags))
    bad=run([d/"sanitized"],tape(denied));(d/"denied.tsv").write_text(bad)
    assert run([d/"release"],tape(denied))==bad
    for case,line in zip(denied,bad.splitlines(),strict=True):
        _,_,events,_=verify(case[:-1],case[-1],line);releases+=len(events)
    count = check_word_images(issuer, src, "resize_trace", d, refs, fuel=1_000_000)
    ref = f"{count} exact Reference sequences and balanced owner histories"
    results[kind]=dict(checked=checked,normal=len(cases),denied=len(denied),actual_rust_clone_or_generator_panics=panics,
                       final_original_seed=seed_moves,release_order_differences=orders,releases=releases,reference=ref)
    print(kind,results[kind],flush=True)
q=dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
       rust=rust,kinds=results)
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
