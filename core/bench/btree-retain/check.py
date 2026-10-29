"""Compare ordered predicate, lookup and post-retain mutation against Rust 1.88."""
from itertools import product
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer, out = map(Path,sys.argv[1:])
out.mkdir()
bins = issuer/".lake/build/bin"
src = here/"words.vive"
forever = (1 << 64)-1

def run(argv, inp=None):
    p = subprocess.run(argv,input=inp,text=True,capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-250:],p.stderr[-1800:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows)

def decode(line):
    return list(map(int,line.split()))

checked = run([bins/"vive","check",src]).strip()
rust = run([os.environ["RUSTC"],"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"],"--edition=2021","-C","opt-level=3","-C","panic=unwind",here/"stock.rs","-o",out/"stock"])

def products(proc, path):
    path.mkdir()
    (path/"unit.c").write_text(run([bins/"nativeC","export",src,proc,"vive_"+proc]))
    for name,flags in (("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        run([os.environ["CC"],*flags,"-std=c11","-DPROBE=vive_"+proc,"-I",issuer/"runtime","-I",path,
             here/"native.c","-o",path/name])

def native(path, cases):
    inp = tape(cases)
    rel = run([path/"release"],inp)
    assert run([path/"fatal"],inp)==rel
    return [decode(l) for l in rel.splitlines()]

sizes=(0,1,2,4,5,8,9,10,11,24,25,48,49,50,98,99,100,101,124,125)
cases=[(n,order,mask,halt) for n in sizes for order,mask in product(range(3),(0,1,85,170,255))
       for halt in sorted({0,n//2,forever})]
# Force packed survivor counts across full-node and tree-height boundaries.
for edge in (9,10,11,99,100,101,999,1000,1001):
    n=next(n for n in range(edge,2*edge+10) if sum((254 >> (k&7))&1 for k in range(1,n+1))==edge)
    cases.extend((n,order,254,forever) for order in range(3))
for n in (999,1000,1001,4096,10000):
    cases.extend((n,order,mask,halt) for order in (0,2) for mask in (0,85,255) for halt in (n//2,forever))
cases = list(dict.fromkeys(cases))
summary = {}
for kind,proc in enumerate(("map_case","set_case")):
    path=out/proc
    products(proc,path)
    refs,refused_inputs=[],[]
    panics = removes = lookups = 0
    with gzip.open(path/"actual-traces.tsv.gz","wt") as raw:
        for start in range(0,len(cases),16):
            part=cases[start:start+16]
            oracle=run([out/"stock"],tape((kind,*c) for c in part)).splitlines()
            results=native(path,[(*c,-1) for c in part])
            for index,(case,expected,actual) in enumerate(zip(part,oracle,results,strict=True),start):
                panic,*events=decode(expected)
                attempts,ok,*image=actual
                assert ok==1 and image==events,(proc,case,ok,next(((i,x,y) for i,(x,y) in enumerate(zip(events,image)) if x!=y),None),len(events),len(image))
                panics+=panic
                removes+=sum((x>>60)==2 for x in image)
                lookups+=sum((x>>60) in (3,4) for x in image)
                print(*case,attempts,*image,file=raw)
                if case[0]<=25 and index%13==0:
                    refs.append((kind,*case,999,1,*image))
                    refused_inputs.extend((*case,j) for j in range(attempts))
        denied=native(path,refused_inputs)
        for j,(case,result) in enumerate(zip(refused_inputs,denied,strict=True)):
            attempts,ok,*image=result
            assert ok==0 and attempts==case[-1]+1 and not image,(proc,case,result[:8])
            if j%11==0: refs.append((kind,*case,0,*image))
            print("denied",*case,attempts,*image,file=raw)
    (path/"reference.tsv").write_text(tape(refs))
    ref=run(["lean","--run",here/"Reference.lean",src,path/"reference.tsv"]).strip()
    summary[proc]=dict(histories=len(cases),caught_predicate_panics=panics,removed=removes,
                       searches=lookups,allocation_denials=len(denied),reference=ref)
    print(proc,summary[proc],flush=True)
summary["source"]=run(["git","-C",here,"rev-parse","HEAD"]).strip()
summary["issuer"]=run(["git","-C",issuer,"rev-parse","HEAD"]).strip()
summary["checked"]=checked
summary["rust"]=rust
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
