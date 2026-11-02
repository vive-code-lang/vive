# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the original finite-grid geometry experiment through three real Core Rust emitters."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.studies.ffmpeg.reservation_products.prepare import issuer_lock, stage_issuer

RECIPES = ROOT / "benchmarks/studies/ffmpeg/reservation_products/issuers"
ISSUERS = ("8d842a96", "8958907a", "26f1f3b4")
GEOMETRY = {
    "ratio-3": (0,2,4096,8,4,2,1300,24),
    "ratio-97": (0,2,4096,8,4,2,43,776),
    "ratio-257": (0,2,4096,8,4,2,4096,2056),
    "ratio-257-period": (0,2,512,8,4,2,512,2056),
    "ratio-257-prefix": (0,2,128,8,4,2,128,2056),
    "ratio-4093": (0,2,24000,8,4,2,6,32744),
    "nonintegral": (0,2,12288,8,4,2,5,8193),
    "single": (0,2,4096,8,32752,2,1,0),
    "shifted": (0,2,8192,8,1060,2,4,328),
    "four-trillion": (0,1,2**42,8,(2**42-2)*8+4,1,1,0),
    "billion-ratio": (0,2,25*10**9+23,8,4,2,28,8*10**9),
}


def expected(values):
    """Classify by examining neighboring intervals in the longer grid."""
    a,w,n,p,b,z,m,q = values
    if a+(n-1)*p+w <= b or b+(m-1)*q+z <= a:
        return 0
    if n > m:
        a,w,n,p,b,z,m,q = b,z,m,q,a,w,n,p
    for row in range(n):
        begin = a+row*p
        nearest = max(0,(begin-b)//q) if q else 0
        for j in (nearest,nearest+1):
            if j < m and begin < b+j*q+z and b+j*q < begin+w:
                return 2
    return 1


def run(argv, **options):
    return subprocess.run(list(map(str,argv)), check=True, **options)


def prepare(role, args, product):
    is_rust = role in ISSUERS
    if is_rust:
        tree = stage_issuer(ROOT,args.sources/role,role)
        with issuer_lock(tree):
            core = tree / "core"
            compiler = core / ".lake/build/bin/nativeRust"
            if args.rebuild or not compiler.is_file():
                with (tree/"nativeRust-build.log").open("w") as log:
                    run([args.lake,"build","nativeRust"],cwd=core,stdout=log,stderr=subprocess.STDOUT)
        src = product/role
        src.mkdir(parents=True,exist_ok=True)
        generated = src/"generated.rs"
        if args.rebuild or not generated.is_file():
            with generated.open("w") as output:
                run([compiler,"export","std/strided_disjoint.vive","byte_rows_relation"],
                    cwd=core,stdout=output)
        shutil.copyfile(HERE/"relation.rs",src/"relation.rs")
    else:
        src = product/role
    for target in args.targets:
        out = src/target
        out.mkdir(parents=True,exist_ok=True)
        exe = out/"geometry"
        if exe.is_file() and not args.rebuild:
            continue
        suffix = "dylib" if platform.system()=="Darwin" else "so"
        library = out/f"librelation.{suffix}"
        if is_rust:
            cpu = ["-C","target-cpu=native"] if target=="native" else []
            run([args.rustc,"--edition=2021","--crate-type=cdylib","-Awarnings",
                 "-C","panic=abort","-C","opt-level=3",*cpu,src/"relation.rs","-o",library])
        else:
            cpu = ["-march=native"] if target=="native" else []
            shared = "-dynamiclib" if suffix=="dylib" else "-shared"
            run([args.cxx,"-std=c++20","-O3","-fPIC",shared,*cpu,HERE/"periodic.cpp","-o",library])
        run([args.cc,"-O3",HERE/"geometry.c",library,f"-Wl,-rpath,{out}","-o",exe])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache",type=Path,default=ROOT/".research-cache/benchmarks/scoped-strides")
    ap.add_argument("--sources",type=Path,help="shared directory of staged issuer trees")
    ap.add_argument("--out",type=Path)
    ap.add_argument("--lake")
    ap.add_argument("--cc",default="clang")
    ap.add_argument("--cxx",default="clang++")
    ap.add_argument("--rustc",default="rustc")
    ap.add_argument("--job",action="append",choices=GEOMETRY)
    ap.add_argument("--target",choices=("generic","native","both"),default="both")
    ap.add_argument("--rounds",type=int,default=3)
    ap.add_argument("--seed",type=int,default=78124)
    ap.add_argument("--cpu",type=int)
    ap.add_argument("--jobs",type=int,default=3)
    ap.add_argument("--rebuild",action="store_true")
    ap.add_argument("--prepare-only",action="store_true")
    args=ap.parse_args()
    args.cache=args.cache.resolve()
    args.sources=(args.sources or args.cache/"issuers").resolve()
    args.targets=("generic","native") if args.target=="both" else (args.target,)
    args.lake=lake_for(ROOT/"core",args.lake)
    product=args.cache/"products"
    roles=(*ISSUERS,"cpp")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda role:prepare(role,args,product),roles))
    if args.prepare_only:
        print(product)
        return
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    selected=args.job or list(GEOMETRY)
    tasks=[(key,role,target) for key in selected for role in roles for target in args.targets
           if max(GEOMETRY[key][2],GEOMETRY[key][6]) <= 10**8 or role in ("26f1f3b4","cpp")]
    rng=random.Random(args.seed)
    samples=[]
    for block in range(args.rounds):
        rng.shuffle(tasks)
        for key,role,target in tasks:
            values=GEOMETRY[key]
            rows=max(values[2],values[6])
            reps=300 if role==ISSUERS[0] and rows>=512 else 2000 if role==ISSUERS[1] and rows>=512 else 20000
            folder=product/role/target
            sample=run([folder/"geometry",reps,*values],cwd=folder,capture_output=True,text=True,timeout=30)
            elapsed,calls,total=map(int,sample.stdout.split())
            if calls != reps or total != reps*expected(values):
                raise ValueError(f"incorrect grid classification for {key}/{role}/{target}")
            samples.append(dict(job=key,role=role,target=target,block=block,elapsed_ns=elapsed,
                                calls=calls,classification_sum=total,ns_per_call=elapsed/calls))
    report=dict(host=platform.platform(),cpu=args.cpu,seed=args.seed,rounds=args.rounds,
                issuers={r:json.loads((RECIPES/f"{r}.json").read_text())["revision"] for r in ISSUERS},
                toolchains={k:subprocess.check_output([v,"--version"],text=True).splitlines()[0]
                            for k,v in {"clang":args.cc,"clang++":args.cxx,"rustc":args.rustc}.items()},
                geometries={k:GEOMETRY[k] for k in selected},samples=samples)
    out=args.out or args.cache/"geometry.json"
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(report,indent=2)+"\n")
    for key in selected:
        for target in args.targets:
            vals=[r["ns_per_call"] for r in samples if r["job"]==key and r["role"]==ISSUERS[-1]
                  and r["target"]==target]
            print(f"{key}/{target}: {statistics.median(vals):.2f} ns/relation, {len(vals)} shipping samples")


if __name__=="__main__":
    main()
