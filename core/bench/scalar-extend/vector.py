"""Compare the public self-extension worker and a one-operation replacement on one real issuer."""
from pathlib import Path
import csv
import json
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
mode,issuer,library,out=sys.argv[1:5];issuer,library,out=map(Path,(issuer,library,out))
prior=Path(sys.argv[5]) if len(sys.argv)>5 else None
suite=library/"bench/vector-extend-within"
sys.path.insert(0,str(suite))
import perf
from scoped_ir import read

products=out/"products"
baseline=out/"initialized"
roles=("checked","alternate","scalar","rust","cpp","cpp-matched") if prior else ("checked","alternate","scalar","rust","cpp")
def directory(role):
    return baseline/"word/checked" if role=="scalar" else products/"word"/role
def save(path,value):
    path.write_text(json.dumps(value,indent=2)+"\n")

def build():
    out.mkdir()
    driver=out/"main.o"
    perf.run([perf.cc,*perf.flags,"-std=c11","-c",suite/"cost.c","-o",driver])
    gold={};bindings={}
    for role in roles:
        target=directory(role);target.mkdir(parents=True)
        exe=target/"ordinary"
        if role=="checked" and prior:
            bindings[role]=perf.native(issuer,target,"word","checked")
        elif role=="checked":
            source=(library/"std/vector_extend_within.vive").read_text()
            (target/"hybrid.vive").write_text(source+"\n"+(here/"vector.vive.in").read_text())
            trial=target/"trial.vive"
            trial.write_text('pub import "hybrid.vive" (hybrid as vector_extend_copy_within)\n')
            bindings[role]=perf.native(issuer,target,"word","checked",trial)
            assert "vv_buffer_extend_within(" in (target/"unit.c").read_text()
        elif role in ("alternate","scalar"):
            source=prior/"std/vector_extend_within.vive" if prior and role=="scalar" else None
            bindings[role]=perf.native(issuer,target,"word","alternate" if role=="alternate" else "checked",source)
        if role in ("checked","alternate","scalar"):
            perf.run([perf.cc,*perf.flags,"-std=c11","-I",issuer/"runtime",target/"unit.c",driver,"-o",exe])
        elif role=="rust":
            perf.rust_library(target/"stock.a","word")
            perf.run([perf.cc,driver,target/"stock.a","-ldl","-lm","-lpthread","-o",exe])
        else:
            source=here/"matched.cpp" if role=="cpp-matched" else suite/"cost.cpp"
            perf.run([perf.cxx,*perf.flags,"-std=c++20",source,driver,"-o",exe])
        for n in (0,7,4096,65536):
            for op in range(len(perf.labels)):
                digest=int(perf.run([exe,str(n),str(op)]))
                assert gold.setdefault(f"{n}/{op}",digest)==digest
    save(products/"controls.json",{"word":gold})
    save(out/"sources.json",dict(issuer=perf.run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
         library=perf.run(["git","-C",library,"rev-parse","HEAD"]).strip(),workers=bindings,
         prior=perf.run(["git","-C",prior,"rev-parse","HEAD"]).strip() if prior else None,
         clangxx=perf.run([perf.cxx,"--version"]).splitlines()[0],flags=perf.flags,
         rust=perf.run([os.environ["RUSTC"],"--version"]).strip(),executions=len(roles)*len(gold)))

def count():
    dest=out/"count";dest.mkdir()
    gold=json.loads((products/"controls.json").read_text())["word"]
    rows=[];profiles=[]
    for n in (4096,65536):
        for op,label in enumerate(perf.labels):
            for role in roles:
                exe=directory(role)/"ordinary"
                row=dict(n=n,operation=label,role=role)
                for scope,symbol in (("whole","vive_within"),("extend","within_work")):
                    output=dest/f"{n}-{label}-{role}-{scope}.callgrind"
                    value=perf.run(["valgrind","--tool=callgrind","--quiet","--collect-atstart=no",
                        "--toggle-collect="+symbol,"--callgrind-out-file="+str(output),exe,str(n),str(op)])
                    assert int(value)==gold[f"{n}/{op}"]
                    pid,total,edges=read(output,["within_work"] if scope=="whole" else [])
                    if scope=="whole": edge=edges["within_work"]
                    else: assert total==edge,(output,total,edge)
                    row[scope]=total;profiles.append([pid,n,label,role,scope,total])
                rows.append(row)
        with (dest/"paired.tsv").open("w") as stream:
            writer=csv.DictWriter(stream,rows[0],delimiter="\t",lineterminator="\n")
            writer.writeheader();writer.writerows(rows)
    save(dest/"profiles.json",profiles)

if mode=="build":build()
elif mode=="count":count()
else:raise SystemExit("use build or count, then ISSUER LIBRARY OUTPUT")
