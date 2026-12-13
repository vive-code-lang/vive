"""Build isolated retain workers, check their complete results and count native instructions."""
import csv
import json
import os
from pathlib import Path
import re
import sys
from support import run

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
bins=issuer/".lake/build/bin"
cc,cxx="/usr/bin/clang-18","/usr/bin/clang++-18"
flags=["-O3","-march=x86-64-v3"]
roles=("vive","rust","cpp")
layouts=("clock-first","clock-padded")
shapes={"empty":(0,85,0),"short":(16,85,2),"keep":(65536,255,0),"remove":(65536,0,0),
        "half":(65536,85,0),"sparse-removal":(4096,254,2),"alternating-insertion":(16384,85,2)}
cases={kind+"-"+name:(*args,which) for which,kind in enumerate(("map","set")) for name,args in shapes.items()}
word=(1<<64)-1

def digest(n,mask,_shape,which):
    removed=[]
    kept=[]
    for rank in range(1,n+1):
        dest=kept if (mask >> (rank&7)) & 1 else removed
        dest.append(rank)
        if not which: dest.append(3*rank+256+rank-1)
    h=0
    for x in removed: h=((h*33)^x)&word
    h ^= n
    for x in kept: h=((h*33)^x)&word
    return h

def native(kind,path):
    source=here/"cost.vive"
    front=run([bins/"vive","check",source]).strip()
    sym="vive_measure_"+kind
    body=run([bins/"nativeC","export",source,"measure_"+kind,sym])
    (path/(kind+"-unit.c")).write_text(body)
    [root]=set(re.findall(r"\b(vv_rt_p_\w+)\(",body.rsplit("bool "+sym+"(",1)[1]))
    inline=r"^static inline(?:\n#if [^\n]*\n__attribute__\(\(always_inline\)\)\n#endif)?\s+bool "
    definition=re.search(inline+root+r"\([^\n]*\) \{\n(.*?)^\}",body,re.M|re.S)
    assert definition, root
    # The measured call takes the original mask and returns the visit count and removal digest.
    # The other four-argument call computes an insertion rank from n, shape and loop index.
    calls=[m for m in re.finditer(r"\b(vv_rt_p_\w+)\((.*)\)\) goto ",definition[1])
           if len(m[2].split(","))==4 and m[2].split(",")[1].strip()=="a1"]
    assert len(calls)==1,(root,[(c[1],c[2]) for c in calls],definition[1])
    worker,arguments=calls[0].groups()
    decl=re.search(inline+worker+r"\(([^\n]*)\);$",body,re.M)
    assert decl,worker
    args=decl[1]
    named=kind+"_work"
    wrapper=("extern void tree_start(void), tree_stop(void);\n"
             f"__attribute__((noinline)) bool {named}({args});\n"
             f"static inline bool clock_work({args}) {{ tree_start(); bool ok={named}(a0,a1,a2,a3); tree_stop(); return ok; }}")
    start,end=definition.span(1)
    body=body[:start]+body[start:end].replace(worker+"(","clock_work(")+body[end:]
    body=body.replace(decl[0],wrapper,1)
    head=decl[0].removesuffix(";")+" {"
    assert body.count(head)==1
    body=body.replace(head,f"__attribute__((noinline)) bool {named}({args}) {{")
    profiled=path/(kind+"-profiled.c")
    profiled.write_text(body)
    obj=path/(kind+".o")
    run([cc,*flags,"-std=c11","-I",issuer/"runtime","-c",profiled,"-o",obj])
    return obj,dict(root=root,worker=worker,arguments=arguments,declaration=args,source=str(source),checked=front)

rustc=os.environ["RUSTC"]
version=run([rustc,"--version"]).strip()
assert version.startswith("rustc 1.88.0 ")
run([cc,*flags,"-std=c11","-c",here/"cost.c","-o",out/"clock.o"])
(out/"spacing.S").write_text(".text\n.p2align 4\n.fill 193,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
run([cc,"-c",out/"spacing.S","-o",out/"spacing.o"])
subjects,bindings,controls={},{},[]
for role in roles:
    path=out/role
    path.mkdir()
    meta={}
    if role=="vive":
        objects=[]
        for kind in ("map","set"):
            obj,meta[kind]=native(kind,path)
            objects.append(obj)
    elif role=="rust":
        objects=[path/"body.a"]
        run([rustc,"--edition=2021","--crate-type=staticlib","-C","opt-level=3","-C","panic=abort",
             "-C","target-cpu=x86-64-v3",here/"cost.rs","-o",objects[0]])
    else:
        objects=[path/"body.o"]
        run([cxx,*flags,"-std=c++20","-c",here/"cost.cpp","-o",objects[0]])
    addresses={"map":set(),"set":set()}
    for layout in layouts:
        exe=path/layout
        prefix=[out/"clock.o"]
        if layout=="clock-padded": prefix.append(out/"spacing.o")
        run([cxx,*flags,*prefix,*objects,"-ldl","-lm","-pthread","-o",exe])
        nm=run(["nm","-n",exe])
        addr={}
        for k in addresses:
            [addr[k]]=re.findall(r"^(\w+) T "+k+"_work$",nm,re.M)
            addresses[k].add(addr[k])
        name=role+"/"+layout
        subjects[name]=str(exe.resolve())
        bindings[name]=dict(workers=meta,addresses=addr,objects=list(map(str,objects)),clock=str(out/"clock.o"))
        for case,args in cases.items():
            expected=digest(*args)
            actual,elapsed=map(int,run([exe,*map(str,args),"1"]).split())
            assert actual==expected and elapsed>0,(name,case,expected,actual,elapsed)
            controls.append((name,case,expected))
    assert all(len(seen)==2 for seen in addresses.values()),addresses

with (out/"instructions.tsv").open("w") as f:
    rows=csv.writer(f,delimiter="\t",lineterminator="\n")
    rows.writerow(("case","n","mask","shape","set","role","digest","region_Ir"))
    for case,args in cases.items():
        expected=digest(*args)
        kind="set" if args[3] else "map"
        for role in roles:
            raw=out/role/(case+".callgrind")
            exe=subjects[role+"/clock-first"]
            actual,elapsed=map(int,run(["valgrind","--tool=callgrind","--collect-atstart=no",
                "--toggle-collect="+kind+"_work","--cache-sim=no","--branch-sim=no",
                "--callgrind-out-file="+str(raw),exe,*map(str,args),"1"]).split())
            assert actual==expected and elapsed>0,(case,role,actual,expected)
            count=int(re.search(r"^totals: (\d+)",raw.read_text(),re.M)[1])
            assert count>0
            rows.writerow((case,*args,role,expected,count))
            f.flush()
config={"candidate":"vive","baselines":["rust","cpp"],"layouts":layouts,"labels":list(cases),
        "case_args":list(cases.values()),"case_sizes":[a[0] for a in cases.values()],"seed":38289,
        "min_pilot_service_ns":30000000,"stage":"ordered-retain-clock","samples":"ordered-retain-samples",
        "region":"The entire retain, including path allocation, mutation, removed-item fold and node index rebuild. Construction and surviving entries are checked outside the interval."}
for key,value in (("subjects",subjects),("bindings",bindings),("controls",controls),("clock-config",config),
                  ("digests",{str(i):digest(*a) for i,a in enumerate(cases.values())}),
                  ("profile",dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),
                                  issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),rust=version))):
    (out/(key+".json")).write_text(json.dumps(value,indent=2)+"\n")
print(len(subjects),"ordered workers;",len(controls),"verified full results")
