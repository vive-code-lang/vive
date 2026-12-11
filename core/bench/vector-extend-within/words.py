"""Compare checked bulk self-copy to actual Rust words and replay every native allocator denial."""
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
def run(argv,inputs=None):
    return subprocess.run(argv,input=inputs,text=True,stdout=subprocess.PIPE,check=True).stdout
def tape(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows)
def unpack(line):
    head,body = line.split("|")
    ok,result,attempts = map(int,head.split())
    return bool(ok),result,attempts,list(map(int,body.split()))
maximum = (1<<64)-1
cases = []
for n in (0,1,6,17,32):
    endpoints = sorted({0,1,n//2,n,n+1,maximum})
    cases.extend((n,cap,a,b,salt) for cap in (n,2*n+3) for a,b in product(endpoints,repeat=2)
                 for salt in (0,0xfedcba9876543210))
rustc = os.environ["RUSTC"]
rust = run([rustc,"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([rustc,"--edition=2021","-O",here/"words.rs","-o",out/"stock"])
stock = run([out/"stock"],tape(cases))
(out/"stock.tsv").write_text(stock)
src = here/"words.vive"
bins = issuer/".lake/build/bin"
checked = run([bins/"vive","check",src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",src,"within","vive_within"]))
for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,here/"native.c","-o",out/name])
def replay(name,rows):
    data = tape(rows)
    release = run([out/"release"],data)
    assert run([out/"sanitized"],data) == release
    (out/(name+".tsv")).write_text(release)
    return release.splitlines()

denied,refs = [],[]
invalid = 0
for c,rustline,line in zip(cases,stock.splitlines(),replay("normal",[(*c,-1) for c in cases]),strict=True):
    ok,result,attempts,items = unpack(line)
    assert ok and [result,*items] == list(map(int,rustline.split()))
    invalid += (result&7)==3
    n,cap,first,stop,salt = c
    denied.extend((*c,i) for i in range(attempts))
    if n in (1,6,17) and cap==n and first in (0,n//2,n) and stop in (n//2,n,n+1):
        refs.append((c, result, items))
for c,line in zip(denied,replay("denied",denied),strict=True):
    n,cap,first,stop,salt,deny = c
    ok,result,attempts,items = unpack(line)
    if cap and deny==0:
        assert not ok and result==maximum and not items and attempts==1
    else:
        assert ok and result==(n<<32)|3 and items==[i^salt for i in range(n)] and attempts==deny+1
count = check_word_images(issuer, src, "within", out, refs, fuel=1_000_000)
ref = f"{count} exact Reference range extensions with balanced owners"
receipt = dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
               checked=checked,rust=rust,cases=len(cases),invalid=invalid,denied=len(denied),reference=ref)
(out/"qualification.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(receipt)
