"""Measure complete checked map/set histories and compare every emitted frame."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

from check import HERE, run, tape, subjects


def inputs():
    for mode in (0,1):
        for label,n,pattern,cut in [
                ("empty",0,"mixed",0),("singleton",1,"mixed",1),
                ("forward",9,"forward",0),("reverse",64,"reverse",7),
                ("independent",127,"mixed",20),("exhausted",127,"forward",130),
                ("mixed",240,"mixed",120),("late-clone",240,"reverse",237)]:
            keys=bytes((i*37+19)%256 for i in range(n))
            steps=min(2*n+5,510)
            if pattern=="forward":
                plan=bytes(0 if i<cut else 2*(i%2) for i in range(steps))
            elif pattern=="reverse":
                plan=bytes(1 if i<cut else 1+2*(i%2) for i in range(steps))
            else:
                plan=bytes((3*i+i//4)%4 for i in range(steps))
            yield ("set" if mode else "map")+"-"+label, (mode,min(cut,steps),-1,keys,plan)


def profile(issuer,out,projections=False):
    out.mkdir()
    compiler=issuer/".lake/build/bin/nativeC"
    cc,rust=os.environ["CC"],os.environ["RUSTC"]
    units=[]
    for kind,source in zip(("map","set"),subjects(out,projections),strict=True):
        name=kind+"_trace"
        unit=out/(name+".c")
        unit.write_text(run([compiler,"export",source,name,"vive_"+name]))
        units.append(unit)
    rust_version=run([rust,"--version"]).strip()
    assert rust_version.startswith("rustc 1.88.0 ")
    run([rust,"--crate-type=staticlib","--edition=2021","-O","-C","target-cpu=x86-64-v3",
         HERE/"cost.rs","-o",out/"libtree.a"])
    flags=["-std=c11","-O3","-march=x86-64-v3","-DTREE_INSTRUCTIONS","-I",issuer/"runtime"]
    run([cc,*flags,*units,HERE/"caller.c","-o",out/"vive"])
    run([cc,*flags,"-DTREE_STOCK",f"-DTREE_RUST_OFFSET={2 if projections else 0}",HERE/"caller.c",out/"libtree.a","-lpthread","-ldl","-lm","-o",out/"rust"])
    rows=[]
    for label,args in inputs():
        if projections:
            _, detail = label.split("-",1)
            label = ("values-" if args[0] else "keys-") + detail
        text=tape([args])
        row=dict(case=label,keys=len(args[3]),steps=len(args[4]),fork=args[1])
        frames=[]
        (out/(label+".input")).write_text(text)
        for target in ("vive","rust"):
            capture=out/(label+"-"+target+".callgrind")
            exec_args=["valgrind","--tool=callgrind","--instr-atstart=no",f"--callgrind-out-file={capture}",out/target]
            p=subprocess.run(list(map(str,exec_args)),input=text,capture_output=True,text=True,check=True)
            (out/(label+"-"+target+".stdout")).write_text(p.stdout)
            (out/(label+"-"+target+".stderr")).write_text(p.stderr)
            count=int(re.search(r"^totals:\s*(\d+)",capture.read_text(),re.M).group(1))
            reported=int(re.search(r"Collected\s*:\s*([\d,]+)",p.stderr).group(1).replace(",",""))
            assert count==reported and count>0
            row[target]=count
            ok,written,_,data=p.stdout.split()
            assert ok=="1" and int(written)==8*(len(args[4])+1)
            frames.append(data)
        assert frames[0]==frames[1],label
        rows.append(row)
    q=dict(source=run(["git","-C",HERE,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
           rust=rust_version,clang=run([cc,"--version"]).splitlines()[0],
           scope="Guest instructions for the whole C call: build the tree by incremental word insertions, construct and clone the iterator, traverse, emit every item and exact length, and drop both cursors and the tree. Caller-owned input and output buffers are outside the marker.",
           rows=rows)
    (out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
    print(len(rows),q["source"])


if __name__=="__main__":
    profile(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),"--projections" in sys.argv[3:])
