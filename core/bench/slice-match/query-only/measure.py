"""Time checked slice queries on prebuilt inputs. Construction and destruction are outside the clock."""
import argparse
import csv
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE/"bench/owned-vector"))
from paired_lifecycle import CLOCK, LAYOUTS, SIZES, measure, write_ratios

KINDS = ("query_word", "query_owner")
ARMS = {"vive": 0, "rust": 0, "cpp": 0}


def answer(n, mode):
    if mode == 0:
        return 7
    if mode == 1:
        return 13 + (n > 0)
    if mode == 4:
        return 13 + (n//2 == 0)
    if mode == 5:
        return 97+n-n//2
    if mode == 7:
        return 13 + (n < 2)
    return 14


def call(*args):
    return sp.check_output(list(map(str,args)), text=True)


def build(out):
    cc, rust = os.getenv("CC","clang-18"), os.getenv("RUSTC","rustc")
    cxx = os.getenv("CXX", "clang++-18")
    cflags = ["-O3", "-std=c11", "-march=x86-64-v3"]
    cxxflags = ["-O3", "-std=c++20", "-march=x86-64-v3"]
    rflags = ["--edition=2021","--crate-type=staticlib","-Copt-level=3","-Ctarget-cpu=x86-64-v3","-Cpanic=abort"]
    workload = HERE.parent/"workload.vive"
    call(cc,*cflags,"-c",HERE/"bridge.c","-o",out/"bridge.o")
    call(cc,*cflags,"-c",CLOCK/"alloc_audit.c","-o",out/"audit.o")
    mapping = {}
    for kind in KINDS:
        owner = kind == "query_owner"
        root = "match_owner" if owner else "match_word"
        actual = call("lean","--run",HERE/"Worker.lean",workload,root,"query").strip()
        mapping[kind] = actual
        scratch=out/kind; scratch.mkdir(exist_ok=True)
        (scratch/"unit.c").write_text(call(CORE/".lake/build/bin/nativeC","export",workload,root,"vive_"+root))
        obj, lib = scratch/"vive.o", scratch/"stock.a"
        call(cc,*cflags,"-I",CORE/"runtime","-I",scratch,f"-DOWNER={int(owner)}",f"-DQUERY={actual}",
             "-DVIVE_OBSERVE=0","-c",HERE/"fixture.c","-o",obj)
        cfg = ["--cfg","owner"] if owner else []
        call(rust,*rflags,*cfg,HERE/"stock.rs","-o",lib)
        cpp = scratch/"cpp.o"
        call(cxx,*cxxflags,f"-DOWNER={int(owner)}","-c",HERE/"stock.cpp","-o",cpp)
        driver = scratch/"driver.o"
        audit_driver = scratch/"audit-driver.o"
        common = ["-DPREPARE=prepare_query", "-DKERNEL=run_query"]
        call(cc,*cflags,*common,"-c",CLOCK/"driver.c","-o",driver)
        call(cc,*cflags,*common,"-DOWNED_ALLOC_AUDIT=1","-c",CLOCK/"driver.c","-o",audit_driver)
        for arm,kernel,linker in (("vive",obj,cc),("rust",lib,cc),("cpp",cpp,cxx)):
            for layout in LAYOUTS:
                objects=(driver,out/"bridge.o",kernel) if layout=="clock-first" else (kernel,out/"bridge.o",driver)
                call(linker,"-Wl,-u,state_query",*objects,"-pthread","-lm","-ldl","-o",out/f"{kind}-{arm}-{layout}")
            call(linker,audit_driver,out/"bridge.o",out/"audit.o",kernel,"-pthread","-lm","-ldl","-o",out/f"{kind}-{arm}-audit")
    env=dict(source=call("git","-C",CORE,"rev-parse","HEAD").strip(), cc=call(cc,"--version").splitlines()[0],
             rust=call(rust,"--version","--verbose").strip(), cxx=call(cxx,"--version").splitlines()[0],
             cflags=cflags,cxxflags=cxxflags,rustflags=rflags,checked_workers=mapping)
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


def check(out):
    rows=[]; functional=0
    for kind,n,mode,arm in product(KINDS,(0,1,4,17,*SIZES),range(8),ARMS):
        expected=answer(n,mode)
        for layout in LAYOUTS:
            exe=out/f"{kind}-{arm}-{layout}"
            for repeats in (1,3):
                assert int(call(exe,n,mode,repeats).split()[0]) == expected*repeats
                functional+=1
        if n not in SIZES:continue
        p=sp.run([out/f"{kind}-{arm}-audit",str(n),str(mode),"3"],text=True,capture_output=True,check=True)
        counts=list(map(int,p.stderr.split()))
        assert counts==[0]*6 and int(p.stdout.split()[0])==3*expected,(kind,n,mode,arm,counts)
        rows.append((kind,n,mode,arm,*counts,expected))
    with (out/"query-allocations.tsv").open("w") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(("kind","n","mode","arm","malloc","calloc","initial_realloc","frees","resizes","sixteen_byte","digest"));w.writerows(rows)
    print(functional,"prebuilt Vive/Rust/C++ executions;",len(rows),"zero-allocation query histories",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--cpu",type=int)
    args=parser.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    build(out);check(out)
    if args.cpu is not None:
        measure(out,args.cpu,list(product(KINDS,SIZES,range(8),LAYOUTS)),lambda k,n,m:answer(n,m),
                175,modes=ARMS,seed=807841,name="query")
        write_ratios(out,"query")
        write_ratios(out,"query","cpp")
