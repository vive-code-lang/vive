"""Exercise the adopted word operation through the complete public vector API and real allocator."""
from pathlib import Path
from itertools import product
import json
import os
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from core.bench.host_oracle import check_word_images

issuer,library,provider,out=sys.argv[1:]; issuer,library,out=map(Path,(issuer,library,out)); out.mkdir()
suite=library/"bench/vector-extend-within"
trial=library/"std/vector_extend_within.vive" if provider=="--installed" else Path(provider)/"products/word/checked/trial.vive"
trace=out/"words.vive"
body=(suite/"words.vive").read_text()
trace.write_text(body.replace("std.vector_extend_within", f'"{os.path.relpath(trial,out)}"'))
def run(argv,data=None):
    p=subprocess.run(argv,input=data,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1400:]))
    return p.stdout
def tape(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows)
def parts(line):
    header,tail=line.split("|")
    ok,result,attempts=map(int,header.split())
    return bool(ok),result,attempts,list(map(int,tail.split()))
maximum=(1<<64)-1
cases=[]
for n in (0,1,3,7,8,16):
    endpoints=sorted({0,1,n//2,n,n+1,maximum})
    cases.extend((n,cap,first,stop,salt) for cap in sorted({n,n+1,2*n+1})
                 for first,stop in product(endpoints,repeat=2) for salt in (maximum,0x1234abcd))
bins=issuer/".lake/build/bin"
checked=run([bins/"vive","check",trace]).strip()
unit=run([bins/"nativeC","export",trace,"within","vive_within"])
assert "vv_buffer_extend_within(" in unit
(out/"unit.c").write_text(unit)
for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,suite/"native.c","-o",out/name])
rust=run([os.environ["RUSTC"],"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"],"--edition=2021","-O",suite/"words.rs","-o",out/"stock"])
oracle=run([out/"stock"],tape(cases));(out/"rust.tsv").write_text(oracle)
def replay(label,rows):
    data=tape(rows)
    release=run([out/"release"],data)
    assert run([out/"sanitized"],data)==release
    (out/(label+".tsv")).write_text(release)
    return release.splitlines()
denied=[]; refs=[]; invalid=0; reserve=0
for c,vec,line in zip(cases,oracle.splitlines(),replay("normal",[(*c,-1) for c in cases]),strict=True):
    ok,result,attempts,items=parts(line)
    assert ok and [result,*items]==list(map(int,vec.split())),(c,line,vec)
    invalid+=(result&7)==3
    denied.extend((*c,i) for i in range(attempts))
    n,cap,first,stop,salt=c
    if n in (1,7,8) and cap==n and first in (0,n//2,n) and stop in (n//2,n,n+1):
        refs.append((c,result,items))
for c,line in zip(denied,replay("denied",denied),strict=True):
    n,cap,first,stop,salt,i=c
    ok,result,attempts,items=parts(line)
    if cap and i==0: assert not ok and result==maximum and attempts==1 and not items
    else:
        assert ok and result==(n<<32)|3 and attempts==i+1 and items==[j^salt for j in range(n)]
        reserve+=1
count=check_word_images(issuer,trace,"within",out,refs,fuel=1_000_000)
ref=f"{count} exact Reference range extensions with balanced owners"
receipt=dict(library=run(["git","-C",library,"rev-parse","HEAD"]).strip(),
             replay=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),checked=checked,rust=rust,
             normal=len(cases),invalid=invalid,denied=len(denied),reserve_denials=reserve,reference=ref)
(out/"qualification.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(receipt)
