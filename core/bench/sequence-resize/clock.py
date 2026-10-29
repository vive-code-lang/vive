"""Build paired elapsed products around the same resize workers used for instruction counts."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from cost import run

issuer, generic, words, output = map(Path,sys.argv[1:5])
kind, payload = sys.argv[5:]
out = output/f"{kind}-{payload}"
out.mkdir(parents=True)
here = Path(__file__).resolve().parent
cc, cxx = "/usr/bin/clang-18", "/usr/bin/clang++-18"
flags = ["-O3", "-march=x86-64-v3"]
ring = ["-DRING"] if kind == "deque" else []
owned = ["-DOWNED"] if payload == "owner" else []
roles = ["checked", *(["alternate"] if payload == "word" else []), "rust", "cpp"]
labels = [f"{method}-{effect}" for method in ("seed","generate") for effect in ("grow-spare","grow-relocate","shrink")]
stage = "resize-clock-"+kind+"-"+payload
controls, subjects, bindings, digests = [], {}, [], {}

def position(exe):
    line, = (s.split() for s in run(["objdump","-t",exe]).splitlines() if s.split()[-1:] == ["resize_work"])
    return int(line[0],16), int(line[-2],16)

run([cc,*flags,*ring,"-std=c11","-c",here/"clock.c","-o",out/"clock.o"])
(out/"spacing.S").write_text('.text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
run([cc,"-c",out/"spacing.S","-o",out/"spacing.o"])
for role in roles:
    directory = out/role
    directory.mkdir()
    donor = words if role == "checked" and payload == "word" else generic
    original_dir = donor/f"{kind}-{payload}"
    stock = original_dir/("vive" if role in ("checked","alternate") else role)
    obj = directory/"timed.o"
    linker, libs = cc, []
    if role in ("checked","alternate"):
        source = (original_dir/"unit.c").read_text()
        source, count = re.subn(r"if \((resize_work\([^\n]+?\))\) goto (L\d+); goto (L\d+);",
            r"{ resize_clock_start(); bool ok = \1; resize_clock_stop(); if (ok) goto \2; goto \3; }",source)
        assert count == 1
        timed = directory/"timed.c"
        timed.write_text("extern void resize_clock_start(void), resize_clock_stop(void);\n" + source)
        run([cc,*flags,"-std=c11","-I",issuer/"runtime","-c",timed,"-o",obj])
    elif role == "cpp":
        linker = cxx
        run([cxx,*flags,*ring,*owned,"-DVIVE_CLOCK","-std=c++20","-c",here/"cost.cpp","-o",obj])
    else:
        obj = directory/"stock.a"
        cfg = (["--cfg","ring"] if ring else []) + (["--cfg","owned"] if owned else [])
        run([os.environ["RUSTC"],"--edition=2021","--crate-name","resize","--crate-type=staticlib",
             "-C","opt-level=3","-C","target-cpu=x86-64-v3","-C","panic=abort",
             "--cfg","vive_clock",*cfg,here/"cost.rs","-o",obj])
        libs = ["-ldl","-lm","-lpthread"]
        member, = {line.split(":")[1] for line in run(["nm","-A","--defined-only",obj]).splitlines()
                   if line.endswith(" T resize_work")}
        (directory/"cost.o").write_bytes(subprocess.check_output(["ar","p",obj,member]))
    old_addr, old_size = position(stock)
    for layout, pad in (("clock-first",[]),("clock-padded",[out/"spacing.o"])):
        exe = directory/layout
        run([linker,out/"clock.o",*pad,obj,*libs,"-o",exe])
        address, size = position(exe)
        entries = {"resize_work": dict(original=old_addr, original_bytes=old_size,
                                       address=address, bytes=size, mod64=address%64)}
        bindings.append(dict(role=role, layout=layout, original=str(stock), object=str(obj), entries=entries))
        subjects[role+"/"+layout] = str(exe)
        for n in (16,65536):
            for op in range(len(labels)):
                scenario = op%3
                cap = 2*n+2 if scenario == 0 else n
                target = n//2 if scenario == 2 else n+n//2
                pivot = n//4 if ring else 0
                args = list(map(str,(n,cap,pivot,target,op//3)))
                gold = int(run([stock,*args]))
                if n == 65536:
                    assert digests.setdefault(str(op),gold) == gold
                for reps in (1,2):
                    value, ns = map(int,run([exe,str(n),str(op),str(reps)]).split())
                    assert value == gold*reps % (1<<64) and ns > 0
                    controls.append([role,layout,n,op,reps,value,ns])
    places = [row["entries"]["resize_work"]["mod64"] for row in bindings if row["role"] == role]
    assert (places[1]-places[0])%64 == 32, (role,places)

config = dict(candidate="checked",baselines=roles[1:],layouts=["clock-first","clock-padded"],labels=labels,
              samples=stage+"-samples",stage=stage,seed=79920,
              region="One resize on a fresh prepared collection. Construction, final output and destruction are outside the clock.")
for name, rows in (("clock-config",config),("subjects",subjects),("bindings",bindings),
                   ("controls",controls),("digests",digests)):
    (out/(name+".json")).write_text(json.dumps(rows,indent=2)+"\n")
print(kind,payload,len(bindings),"linked workers",len(controls),"elapsed controls",flush=True)
