"""Prepare two placements of the same self-extension worker and validate complete outputs."""
import json
from pathlib import Path
import re
import subprocess
import sys

from perf import cc, cxx, flags, here, labels, roles, run, rust_library

issuer, products, scalar, root = map(Path,sys.argv[1:5])
payload = sys.argv[5]
out = root/payload
out.mkdir(parents=True)
contenders = list(roles[payload])
if payload == "word":
    contenders.insert(2,"scalar")
    if (products/payload/"cpp-matched/ordinary").is_file():
        contenders.insert(1,"cpp-matched")
controls, bindings, subjects = [], [], {}
all_digests = json.loads((products/"controls.json").read_text())[payload]

def position(exe):
    row, = (l.split() for l in run(["objdump","-t",exe]).splitlines() if l.split()[-1:] == ["within_work"])
    return int(row[0],16), int(row[-2],16)

run([cc,*flags,"-std=c11","-DWITHIN_CLOCK","-c",here/"cost.c","-o",out/"clock.o"])
(out/"spacing.S").write_text('.text\n.p2align 4\n.fill 32,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
run([cc,"-c",out/"spacing.S","-o",out/"spacing.o"])
for role in contenders:
    donor = scalar/payload/"checked" if role == "scalar" else products/payload/role
    stock = donor/"ordinary"
    timed = out/role
    timed.mkdir()
    obj = timed/"timed.o"
    linker, libs = cc, []
    if role == "rust":
        obj = timed/"stock.a"
        rust_library(obj,payload,clock=True)
        member, = {line.split(":")[1] for line in run(["nm","-A","--defined-only",obj]).splitlines()
                   if line.endswith(" T within_work")}
        (timed/"cost.o").write_bytes(subprocess.check_output(["ar","p",obj,member]))
        libs = ["-ldl","-lm","-lpthread"]
    elif role in ("cpp","cpp-matched"):
        linker = cxx
        opts = ["-DOWNED"] if payload == "owner" else []
        source=here.parent/"scalar-extend/matched.cpp" if role=="cpp-matched" else here/"cost.cpp"
        run([cxx,*flags,*opts,"-DWITHIN_CLOCK","-std=c++20","-c",source,"-o",obj])
    else:
        src, hits = re.subn(r"if \((within_work\([^\n]+?\))\) goto (L\d+); goto (L\d+);",
            r"{ within_start(); bool ok = \1; within_stop(); if (ok) goto \2; goto \3; }",
            (donor/"unit.c").read_text())
        assert hits == 1
        (timed/"timed.c").write_text("extern void within_start(void), within_stop(void);\n"+src)
        run([cc,*flags,"-std=c11","-I",issuer/"runtime","-c",timed/"timed.c","-o",obj])
    old_addr,old_size = position(stock)
    places = []
    for layout,pad in (("clock-first",[]),("clock-padded",[out/"spacing.o"])):
        exe = timed/layout
        run([linker,out/"clock.o",*pad,obj,*libs,"-o",exe])
        addr,size = position(exe)
        places.append(addr % 64)
        entry = dict(original=old_addr,original_bytes=old_size,address=addr,bytes=size,mod64=addr%64)
        bindings.append(dict(role=role,layout=layout,original=str(stock),object=str(obj),
                             entries={"within_work":entry}))
        subjects[f"{role}/{layout}"] = str(exe)
        for n in (7,65536):
            for op in range(len(labels)):
                gold = all_digests[f"{n}/{op}"]
                for reps in (1,2):
                    val,ns = map(int,run([exe,str(n),str(op),str(reps)]).split())
                    assert val == (gold*reps) % (1<<64) and ns > 0,(role,layout,n,op)
                    controls.append([role,layout,n,op,reps,val,ns])
    assert (places[1]-places[0]) % 64 == 32,(role,places)

stage = "within-clock-"+payload
config = dict(candidate="checked",baselines=contenders[1:],layouts=["clock-first","clock-padded"],labels=labels,
              samples=stage+"-samples",stage=stage,seed=98231,
              region="One self-extension on a fresh vector. Setup, verification and destruction are outside the clock.")
digests = {str(op):all_digests[f"65536/{op}"] for op in range(len(labels))}
for name,value in (("clock-config",config),("subjects",subjects),("bindings",bindings),("controls",controls),("digests",digests)):
    (out/(name+".json")).write_text(json.dumps(value,indent=2)+"\n")
print(payload,len(bindings),"linked placements",len(controls),"checked controls",flush=True)
