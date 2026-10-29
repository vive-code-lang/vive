"""Bind complete extraction workers, verify every survivor and measure their instructions."""
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer, previous, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer/".lake/build/bin"
cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
flags = ["-O3", "-march=x86-64-v3"]
forever = (1 << 64) - 1
cases = {"empty":(0,85,forever), "short-mixed":(16,85,forever), "keep-all":(65536,0,forever),
         "extract-half":(65536,85,forever), "extract-all":(65536,255,forever),
         "stop-eight":(65536,85,8), "one-of-eight":(4096,1,forever)}
roles = ("extract","cursor","rust","cpp")
layouts = ("clock-first","clock-padded")

def run(argv):
    p = subprocess.run(argv, text=True, capture_output=True, env=os.environ | {"LD_BIND_NOW":"1"})
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-340:],p.stderr[-2000:]))
    return p.stdout

def digest(n, mask, limit):
    selected, survivors = [], []
    visited = 0
    for value in range(1,n+1):
        if len(selected) == limit:
            survivors.append(value)
        else:
            changed = value+256+visited
            visited += 1
            target = selected if (mask >> (value & 7)) & 1 else survivors
            target.append(changed)
    result = 0
    for value in selected+survivors:
        result = ((result*33)^value) & forever
    return result

def native(role, path):
    library = (here.parents[1] if role=="extract" else previous)/"std/linked_list.vive"
    worker = here/("walk.vive.in" if role=="extract" else "cursor.vive.in")
    src = path/"caller.vive"
    src.write_text((here/"cost.vive.in").read_text().replace("@LIBRARY@",os.path.relpath(library,path))
                  .replace("@WORKER@",worker.read_text()))
    checked = run([bins/"vive","check",src]).strip()
    body = run([bins/"nativeC","export",src,"measure_extract","vive_measure_extract"])
    (path/"unit.c").write_text(body)
    exported = body.split("bool vive_measure_extract(")[-1]
    roots = re.findall(r"\b(vv_p_\w+)\(", exported)
    assert len(set(roots)) == 1, roots
    root = roots[0]
    definition = re.search(r"^static inline bool "+root+r"\([^\n]*\) \{\n(.*?)^\}",body,re.M|re.S)
    assert definition, root
    calls = [(m.group(1),m.group(2)) for m in re.finditer(r"\b(vv_p_\w+)\((.*)\)\) goto ",definition[1])
             if len(m.group(2).split(",")) == 4]
    assert len(calls)==1,(root,calls,definition[1])
    symbol,_ = calls[0]
    declaration = re.search(r"^static inline bool "+symbol+r"\(([^\n]*)\);$",body,re.M)
    assert declaration, symbol
    args = declaration[1]
    wrapper = ("extern void list_start(void), list_stop(void);\n"
               f"__attribute__((noinline)) bool extract_work({args});\n"
               f"static inline bool clock_walk({args}) {{ list_start(); bool ok=extract_work(a0,a1,a2,a3); list_stop(); return ok; }}")
    left,right = definition.span(1)
    body = body[:left]+body[left:right].replace(symbol+"(","clock_walk(")+body[right:]
    body = body.replace(declaration[0],wrapper,1)
    head = f"static inline bool {symbol}({args}) {{"
    assert body.count(head)==1
    body = body.replace(head,f"__attribute__((noinline)) bool extract_work({args}) {{",1)
    profiled = path/"profiled.c"
    profiled.write_text(body)
    run([cc,*flags,"-std=c11","-I",issuer/"runtime","-c",profiled,"-o",path/"body.o"])
    return {"source":str(library),"issuer":str(bins),"root":root,"worker":symbol,
            "arguments":args,"call_arguments":calls[0][1],"checked":checked}

rustc = os.environ["RUSTC"]
version = run([rustc,"--version"]).strip()
assert version.startswith("rustc 1.88.0 ")
run([cc,*flags,"-c",here/"cost.c","-o",out/"clock.o"])
(out/"spacing.S").write_text(".text\n.p2align 4\n.fill 193,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
run([cc,"-c",out/"spacing.S","-o",out/"spacing.o"])
subjects, bindings, controls = {}, {}, []
for role in roles:
    path = out/role
    path.mkdir()
    meta = {}
    if role in ("extract","cursor"):
        meta = native(role,path)
    elif role == "cpp":
        run([cxx,*flags,"-std=c++17","-c",here/"cost.cpp","-o",path/"body.o"])
    else:
        run([rustc,"--edition=2021","--crate-type=staticlib","-C","opt-level=3","-C","panic=abort",
             "-C","target-cpu=x86-64-v3",here/"cost.rs","-o",path/"body.a"])
    obj = path/("body.a" if role=="rust" else "body.o")
    addresses = set()
    for layout in layouts:
        exe = path/layout
        objects = [out/"clock.o"]
        if layout=="clock-padded": objects.append(out/"spacing.o")
        run([cxx,*flags,*objects,obj,"-lm","-ldl","-pthread","-o",exe])
        [addr] = re.findall(r"^(\w+) T extract_work$",run(["nm","-n",exe]),re.M)
        addresses.add(addr)
        key = role+"/"+layout
        subjects[key] = str(exe.resolve())
        bindings[key] = meta | {"worker_address":addr,"body":str(obj),"clock":str(out/"clock.o")}
        for name, args in cases.items():
            gold = digest(*args)
            actual, elapsed = map(int,run([exe,*map(str,args),"1"]).split())
            assert actual==gold and elapsed>0,(key,name,actual,gold,elapsed)
            controls.append((key,name,gold))
    assert len(addresses)==2,role

with (out/"instructions.tsv").open("w") as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    w.writerow(("case","size","mask","limit","role","digest","region_Ir"))
    for name,args in cases.items():
        gold=digest(*args)
        for role in roles:
            raw=out/role/(name+".callgrind")
            exe=subjects[role+"/clock-first"]
            control=run(["valgrind","--tool=callgrind","--collect-atstart=no","--toggle-collect=extract_work",
                         "--cache-sim=no","--branch-sim=no","--callgrind-out-file="+str(raw),exe,*map(str,args),"1"]).split()
            assert int(control[0])==gold and int(control[1])>0,(name,role,control,gold)
            count=int(re.search(r"^totals: (\d+)",raw.read_text(),re.M)[1])
            assert count>0
            w.writerow((name,*args,role,gold,count));f.flush()
config={"candidate":"extract","baselines":["cursor","cpp","rust"],"layouts":layouts,"labels":list(cases),
        "case_args":list(cases.values()),"case_sizes":[v[0] for v in cases.values()],"seed":99831,
        "min_pilot_service_ns":30000000,"stage":"linked-extract-clock","samples":"linked-extract-samples",
        "region":"Complete forward extraction including predicate mutation and selected-item fold; list preparation and survivor drain are outside."}
for name,data in (("subjects",subjects),("bindings",bindings),("controls",controls),("clock-config",config),
                  ("digests",{str(i):digest(*v) for i,v in enumerate(cases.values())}),
                  ("profile",{"source":run(["git","-C",here,"rev-parse","HEAD"]).strip(),
                              "issuer":run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
                              "cursor_library":run(["git","-C",previous,"rev-parse","HEAD"]).strip(),"rust":version})):
    (out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
print(f"{len(subjects)} linked workers, {len(controls)} whole-result controls",flush=True)
