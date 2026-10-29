"""Compare exact reserve contents, physical runs, owner identities and native allocation failures."""
from pathlib import Path
import json
import os
import struct
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
def run(argv, data=None):
    p=subprocess.run(argv,input=data,text=True,capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-250:],p.stderr[-1200:]))
    return p.stdout
def tape(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows)
def unpack(line):
    header,events=line.split("|")
    ok,result,attempts,*words=map(int,header.split())
    drops=[tuple(map(int,v.split(":"))) for v in events.split()]
    assert len(dict(drops))==len(drops)
    return bool(ok),result,attempts,words,drops

maximum=(1<<64)-1
cases=[]
for n in (0,1,3,4,7,8,15,16,31):
    cap=1<<(n-1).bit_length() if n else 0
    for pivot in sorted({0,n//4,n//2,3*n//4,n}):
        for extra in sorted({0,1,2,cap-n,cap+1,cap//2+2,2*cap+3,1<<63,maximum}):
            for mode in range(5):
                cases.append((n,cap,pivot,extra,mode))
rustc=os.environ["RUSTC"]
rust=run([rustc,"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([rustc,"--edition=2021","-O",here/"stock.rs","-o",out/"stock"])
stock=run([out/"stock"],tape(cases));(out/"stock.tsv").write_text(stock)
src=here/"trace.vive"; bins=issuer/".lake/build/bin"
checked=run([bins/"vive","check",src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",src,"exact_trace","vive_exact_trace"]))
for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,here/"native.c","-o",out/name])
def replay(label,rows):
    data=tape(rows); result=run([out/"release"],data)
    (out/(label+".tsv")).write_text(result)
    assert run([out/"sanitized"],data)==result
    return result.splitlines()
normal=replay("normal",[(*c,-1) for c in cases])
width_errors=[]; by_case={}; references=[]; releases=nonpower=wrapped=overflows=0
for c,line,oracle in zip(cases,normal,stock.splitlines(),strict=True):
    ok,result,attempts,words,drops=unpack(line)
    expected,rustdrops=oracle.split("|")
    phase,cap,width,*values=map(int,expected.split())
    assert ok and result==phase and words[0]==cap and words[2:]==values,(c,line,oracle)
    assert [tag for _,tag in drops]==list(map(int,rustdrops.split())),(c,line,oracle)
    if words[1]!=width:width_errors.append([c,words[1],width])
    by_case[c]=(attempts,drops)
    releases+=len(drops); nonpower+=cap>0 and cap&(cap-1)!=0; wrapped+=words[1]<c[0]
    overflows+=(phase&7)==3
    n,initial_cap,pivot,extra,mode=c
    if n in (0,4,7,8) and pivot in (0,n//2) and extra in (0,1,initial_cap//2+2,maximum) and mode in (0,1,3,4):
        references.append((*c,result,*b"".join(struct.pack("<Q",word) for word in [cap,width,*values])))
denied=[]
for c in cases:
    n,cap,pivot,extra,mode=c
    if mode==0 and n in (0,3,8,15) and pivot in (0,n//2,n):
        denied.extend((*c,i) for i in range(by_case[c][0]))
reserve_denials=0
for row,line in zip(denied,replay("denied",denied),strict=True):
    c=row[:5]; n,cap,pivot,extra,mode,i=row
    ok,result,attempts,words,drops=unpack(line)
    setup=by_case[(n,cap,pivot,0,0)][0]
    expected={a:tag for a,tag in by_case[c][1] if a<i}
    assert dict(drops)==expected,(row,line)
    if i<setup:
        assert not ok and result==maximum,(row,line)
    else:
        assert ok and result==(n<<3)|3 and words[0]==cap and words[2:]==list(range(n)),(row,line)
        reserve_denials+=1
    releases+=len(drops)
(out/"split-differences.json").write_text(json.dumps(width_errors)+"\n")
(out/"reference.tsv").write_text(tape(references))
reference=run(["lean","--run",here/"Reference.lean",src,out/"reference.tsv"]).strip()
q=dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
       rust=rust,checked=checked,cases=len(cases),wrapped=wrapped,nonpower=nonpower,overflow_refusals=overflows,
       denied=len(denied),reserve_denials=reserve_denials,tracked_releases=releases,split_differences=len(width_errors),reference=reference)
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
print(q,flush=True)
assert not width_errors,width_errors[:1]
