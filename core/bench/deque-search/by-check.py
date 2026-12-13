"""Replay each Rust VecDeque comparison against the same original Vive resident."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import os
import struct
import subprocess
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0, str(core.parent))
from core.bench.host_oracle import run_lean
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
src=here/"by.vive"
bins=issuer/".lake/build/bin"
maximum=(1<<64)-1
def run(args,stdin=None):
    p=subprocess.run(args,input=stdin,text=True,capture_output=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stdout[-300:],p.stderr[-1400:]))
    return p.stdout
def tape(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows)
def parse(line):
    head,tail=line.split("|")
    ok,result,attempts,count,*parts=head.split()
    events=[tuple(map(int,x.split(","))) for x in parts]
    assert int(count)==len(events)==len({a for a,_,_ in events}) and all(b==16 for _,b,_ in events)
    return int(ok),int(result),int(attempts),events,list(map(int,tail.split()))
cases=[]
for n in (*range(13),15,16,17,31,32,33,63,64,65,127,128,129,257):
    pivots=range(n+1) if n<18 else sorted({0,1,n//4,n//2,n-1,n})
    needles=sorted({0,1,2,3,n//4,n//2,n,maximum,*(range(n//2+3) if n<13 else ())})
    cases.extend((n,p,k,m) for p,k,m in product(pivots,needles,range(6)))
rustc=os.environ["RUSTC"]
rust=run([rustc,"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([rustc,"--edition=2021","-O",here/"by.rs","-o",out/"stock"])
stock=run([out/"stock"],tape(cases))
(out/"rust.tsv").write_text(stock)
checked=run([bins/"vive","check",src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",src,"by_trace","vive_by_trace"]))
for name,flags in [("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,here/"by.c","-o",out/name])
inputs=[(*c,512,-1) for c in cases]
primary=run([out/"release"],tape(inputs))
(out/"normal.tsv").write_text(primary)
assert run([out/"sanitized"],tape(inputs))==primary
refused=[];expected=[];trace_count=wrapped=hits=seam_hits=releases=0
with (out/"reference.tsv").open("w") as refs:
    for c,r,line in zip(cases,stock.splitlines(),primary.splitlines(),strict=True):
        n,pivot,needle,mode=c
        front,back,packed,*trace=map(int,r.split())
        ok,result,attempts,events,actual=parse(line)
        assert ok and result==packed and actual==trace and len(trace)==packed%65536
        pos,found=divmod(packed>>16,2)
        assert pos<=n and (not found or pos<n) and all(0<token<=4*n for token in trace)
        keys=[(i//4)*2 for i in range(n)]
        if mode!=5:
            ranks=[v>>1 for v in keys] if mode==2 else keys
            if found:assert mode!=3 and ranks[pos]==needle
            else:assert pos==sum(v<needle for v in ranks)
        assert attempts==n+int(n!=0) and Counter(h for _,_,h in events)==Counter(range(n))
        if back:
            assert front==pivot and (trace[0]-1)//4==pivot
            wrapped+=1
            if found and len(trace)==1:seam_hits+=1
        trace_count+=len(trace);hits+=found;releases+=len(events)
        if n in (0,3,8) and pivot in (0,1,n) and needle in (0,3,maximum) and mode in (0,2,3,4,5):
            image=b"".join(struct.pack("<Q",t) for t in trace)
            print(*c,result,*image,file=refs)
        if n in (1,8,65) and pivot in (0,1,n) and needle==2 and mode in (0,2,3,4,5):
            build_ids=list(reversed(range(pivot)))+list(range(pivot,n))
            for deny in range(attempts):
                refused.append((*c,512,deny));expected.append((deny+1,build_ids[:max(0,deny-1)],[]))
            if trace:
                for size in sorted({0,8*len(trace)-1}):
                    refused.append((*c,size,-1));expected.append((attempts,list(range(n)),trace[:size//8]))
denied=run([out/"sanitized"],tape(refused))
(out/"refused.tsv").write_text(denied)
assert run([out/"release"],tape(refused))==denied
for given,expect,line in zip(refused,expected,denied.splitlines(),strict=True):
    ok,result,attempts,events,actual=parse(line)
    expected_attempts,heads,prefix=expect
    assert not ok and result==maximum and attempts==expected_attempts and actual==prefix,(given,line,expect)
    assert Counter(h for _,_,h in events)==Counter(heads)
    releases+=len(events)
reference = run_lean(issuer, here/"ByReference.lean", src, out/"reference.tsv")
result=dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
            rust=rust,checked=checked,cases=len(cases),wrapped=wrapped,comparisons=trace_count,hits=hits,immediate_boundary_hits=seam_hits,
            allocation_denials=sum(c[-1]>=0 for c in refused),short_output=sum(c[-1]<0 for c in refused),releases=releases,reference=reference)
(out/"qualification.json").write_text(json.dumps(result,indent=2)+"\n");print(result)
