"""Time checked windows and chunks on resident inputs using Rust as a paired control."""
from functools import cache
from itertools import product
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[2]
sys.path.insert(0,str(CORE))
from bench.host_oracle import export_workers
sys.path.insert(0,str(CORE/"bench/owned-vector"))
from paired_lifecycle import ARMS,CLOCK,LAYOUTS,SIZES,measure,write_ratios

KINDS=("traversal_word","traversal_owner")
MODES=range(12)
MASK=2**64-1


def extents(n,mode):
    if mode==0:
        return [n]
    if mode in (1,2,3,11):
        width={1:1,2:3,3:8,11:MASK}[mode]
        return [width]*max(n-width+1,0)
    width={4:1,5:3,6:8,7:3,8:3,9:8,10:MASK}[mode]
    full,rem=divmod(n,width)
    parts=[width]*full
    if mode<8 and rem:parts.append(rem)
    if mode in (6,7,9):
        ordered=[];left=0;right=len(parts)
        while left<right:
            ordered.append(parts[left]);left+=1
            if left<right:
                right-=1;ordered.append(parts[right])
        parts=ordered
    if mode>=8:parts.append(rem)
    return parts


@cache
def expected(n,mode):
    h=7
    for length in extents(n,mode):
        h=(33*h+length)&MASK
        if length:h=(33*h+int(length==1))&MASK
    return h


def call(*args):
    return sp.check_output(list(map(str,args)),text=True)


def traversal(source, kind):
    unit, names = export_workers(CORE, source, kind, "vive_" + kind, ["traverse"])
    return unit, names["traverse"]


def build(out,support,*,workload=HERE,kinds=KINDS,fixture=HERE/"fixture.c",emit=traversal):
    cc,rust=os.getenv("CC","clang-18"),os.getenv("RUSTC","rustc")
    cflags=["-O3","-std=c11","-march=x86-64-v3"]
    rflags=["--edition=2021","--crate-type=staticlib","-Copt-level=3","-Ctarget-cpu=x86-64-v3","-Cpanic=abort"]
    call(cc,*cflags,"-c",support/"bridge.c","-o",out/"bridge.o")
    call(cc,*cflags,"-c",CLOCK/"alloc_audit.c","-o",out/"audit.o")
    workers={}
    for kind in kinds:
        owner=kind.endswith("_owner")
        sub=out/kind;sub.mkdir(exist_ok=True)
        unit,symbol=emit(workload/"workload.vive",kind)
        workers[kind]=symbol
        (sub/"unit.c").write_text(unit)
        call(cc,*cflags,"-I",CORE/"runtime","-I",sub,f"-DOWNER={int(owner)}",f"-DTRAVERSE={symbol}",
             "-DVIVE_OBSERVE=0","-c",fixture,"-o",sub/"vive.o")
        call(rust,*rflags,*(["--cfg","owner"] if owner else []),workload/"stock.rs","-o",sub/"stock.a")
        call(cc,*cflags,"-DPREPARE=prepare_query","-DKERNEL=run_query","-c",CLOCK/"driver.c","-o",sub/"driver.o")
        call(cc,*cflags,"-DPREPARE=prepare_query","-DKERNEL=run_query","-DOWNED_ALLOC_AUDIT=1","-c",CLOCK/"driver.c","-o",sub/"audit-driver.o")
        for arm,kernel in (("vive",sub/"vive.o"),("rust",sub/"stock.a")):
            for layout in LAYOUTS:
                objects=(sub/"driver.o",out/"bridge.o",kernel) if layout=="clock-first" else (kernel,out/"bridge.o",sub/"driver.o")
                call(cc,"-Wl,-u,state_query",*objects,"-pthread","-lm","-ldl","-o",out/f"{kind}-{arm}-{layout}")
            call(cc,sub/"audit-driver.o",out/"bridge.o",out/"audit.o",kernel,"-pthread","-lm","-ldl","-o",out/f"{kind}-{arm}-audit")
    info=dict(source=call("git","-C",CORE,"rev-parse","HEAD").strip(),support=call("git","-C",support,"rev-parse","HEAD").strip(),
              cc=call(cc,"--version").splitlines()[0],rust=call(rust,"--version","--verbose").strip(),workers=workers,cflags=cflags,rflags=rflags)
    (out/"environment.json").write_text(json.dumps(info,indent=2)+"\n")


def check(out,*,workload=HERE,kinds=KINDS,modes=MODES,oracle=expected):
    controls=refs=0;rows=[]
    for kind,n,mode in product(kinds,(0,1,4,17,*SIZES),modes):
        digest=oracle(n,mode)
        if n<=17:
            report=json.loads(call(CORE/".lake/build/bin/nativeC","reference",workload/"workload.vive",kind,n,mode,"--fuel","5000000"))
            assert report==dict(status="ok",result=digest),(kind,n,mode,report,digest)
            refs+=1
        for arm in ARMS:
            for layout,repeat in product(LAYOUTS,(1,3)):
                got=call(out/f"{kind}-{arm}-{layout}",n,mode,repeat).split()
                assert int(got[0])==digest*repeat&MASK,(kind,n,mode,repeat,got,digest)
                controls+=1
            if n not in SIZES:continue
            result=sp.run([out/f"{kind}-{arm}-audit",str(n),str(mode),"3"],text=True,capture_output=True,check=True)
            counts=list(map(int,result.stderr.split()))
            assert counts==[0]*6 and int(result.stdout.split()[0])==3*digest&MASK,(kind,n,mode,counts,result.stdout)
            rows.append((kind,n,mode,arm,*counts,digest))
    with (out/"traversal-allocations.tsv").open("w") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(("kind","n","mode","arm","malloc","calloc","initial_realloc","frees","resizes","sixteen_byte","digest"));w.writerows(rows)
    print(controls,"prebuilt native/Rust executions;",refs,"Reference;",len(rows),"zero-allocation traversal rows")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--support",type=Path,default=CORE/"bench/slice-match/query-only",help="directory containing the resident timing bridge")
    p.add_argument("--out",type=Path,required=True);p.add_argument("--cpu",type=int)
    args=p.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    build(out,args.support.resolve());check(out)
    if args.cpu is not None:
        measure(out,args.cpu,list(product(KINDS,SIZES,MODES,LAYOUTS)),lambda k,n,m:expected(n,m),175,
                modes=ARMS,seed=808677,name="traversal")
        write_ratios(out,"traversal")
