"""Measure the actual join body with matched C++ and the stock Rust implementation."""
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
bins=issuer/".lake/build/bin"
cc,cxx="/usr/bin/clang-18","/usr/bin/clang++-18"
flags=["-O3","-march=x86-64-v3"]
rustc=os.environ["RUSTC"]
cases={"no-rows":(0,0,1),"empty-rows":(4096,0,1),"one-row":(1,65536,4),
       "large-rows":(16,4096,1),"medium-rows":(256,256,4),"short-rows":(4096,16,1),
       "no-separator":(256,256,0)}
roles=("word","generic","rust","cpp")
mask=(1<<64)-1

def run(argv):
    p=subprocess.run(argv,text=True,capture_output=True,env=os.environ|{"LD_BIND_NOW":"1"})
    if p.returncode:raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-2200:]))
    return p.stdout

def expected(n,width,gap):
    values=[]
    for i in range(n):
        if i:values.extend(range(n*width+1,n*width+gap+1))
        values.extend(range(i*width+1,(i+1)*width+1))
    h=len(values)
    for value in reversed(values):h=((h*33)^value)&mask
    return h

def native(role,target,include):
    src=target/"caller.vive";text=(here/"cost.vive.in").read_text()
    text=text.replace("@LIBRARY@",os.path.relpath(here.parents[1]/"std/slice_join.vive",target))
    text=text.replace("@GENERIC@",(here/"generic.vive.in").read_text() if role=="generic" else "")
    src.write_text(text.replace("@JOIN@","join_generic" if role=="generic" else "slice_join_words"))
    checked=run([bins/"vive","check",src]).strip()
    body=run([bins/"nativeC","export",src,"measure_join","vive_measure_join"])
    (target/"unit.c").write_text(body)
    args="const vv_slice *restrict a0, const vv_slice *restrict a1, vv_buffer *restrict a2"
    prefix=r"static inline(?: |\n#if .+\n__attribute__\(\(always_inline\)\)\n#endif\n)"
    signatures=re.findall(r"^("+prefix+r"bool (vv_p_[0-9]+)\("+re.escape(args)+r"\));$",body,re.M)
    assert len(signatures)==1,(role,signatures)
    signature,symbol=signatures[0]
    lines=body.splitlines(keepends=True)
    head=signature.splitlines()[-1]
    calls=[i for i,l in enumerate(lines) if symbol+"(" in l and not l.startswith(head)]
    assert len(calls)==1,(role,symbol,calls)
    lines[calls[0]]=lines[calls[0]].replace(symbol+"(","join_profiled(")
    declaration=signature+";"
    definition=signature+" {"
    named=f"__attribute__((noinline)) bool join_work({args})"
    wrapper=("extern void join_start(void),join_stop(void);\n"+named+";\n"
             +f"static inline bool join_profiled({args}) {{ join_start(); bool ok=join_work(a0,a1,a2); join_stop(); return ok; }}")
    bound="".join(lines).replace(declaration,wrapper,1)
    assert bound.count(definition)==1
    bound=bound.replace(definition,named+" {",1)
    source=target/"profiled.c";source.write_text(bound)
    run([cc,*flags,"-std=c11","-I",include,"-c",source,"-o",target/"body.o"])
    return {"role":role,"callee":symbol,"signature":args,"caller_line":calls[0]+1,"checked":checked}

version=run([rustc,"--version"]).strip()
assert version.startswith("rustc 1.88.0 ")
run([cc,*flags,"-std=c11","-c",here/"cost.c","-o",out/"clock.o"])
bindings=[]
for role in roles:
    path=out/role;path.mkdir()
    if role in ("word","generic"):bindings.append(native(role,path,issuer/"runtime"))
    elif role=="rust":
        run([rustc,"--edition=2021","--crate-type=staticlib","-C","opt-level=3","-C","target-cpu=x86-64-v3",
             "-C","panic=abort",here/"cost.rs","-o",path/"body.a"])
    else:
        run([cxx,*flags,"-std=c++17","-c",here/"cost.cpp","-o",path/"body.o"])
    obj=path/("body.a" if role=="rust" else "body.o")
    run([cxx,*flags,out/"clock.o",obj,"-lm","-ldl","-pthread","-o",path/"clock"])
    assert re.search(r" T join_work$",run(["nm",path/"clock"]),re.M)
(out/"bindings.json").write_text(json.dumps(bindings,indent=2)+"\n")
with (out/"instructions.tsv").open("w") as f:
    table=csv.writer(f,delimiter="\t",lineterminator="\n")
    table.writerow(("shape","rows","width","gap","role","digest","region_Ir"))
    for name,case in cases.items():
        digest=expected(*case)
        args=list(map(str,(*case,1)))
        for role in roles:
            control=run([out/role/"clock",*args]).split()
            assert len(control)==2 and int(control[0])==digest and int(control[1])>0,(case,role,control,digest)
            raw=out/role/(name+".callgrind")
            actual=run(["valgrind","--tool=callgrind","--collect-atstart=no","--toggle-collect=join_work","--cache-sim=no","--branch-sim=no",
                        "--callgrind-out-file="+str(raw),out/role/"clock",*args]).split()
            assert len(actual)==2 and int(actual[0])==digest and int(actual[1])>0,(case,role,actual)
            value=int(re.search(r"^totals: (\d+)",raw.read_text(),re.M)[1])
            assert value>0,(case,role,value)
            table.writerow((name,*case,role,digest,value));f.flush()
summary={"source":run(["git","-C",here,"rev-parse","HEAD"]).strip(),"issuer":run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
         "rust":version,"clang":run([cc,"--version"]).splitlines()[0],"cases":len(cases),"roles":roles,
         "region":"one complete join, including result allocation, excluding row construction, digest and destruction"}
(out/"profile.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary)
