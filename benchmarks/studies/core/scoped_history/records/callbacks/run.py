#!/usr/bin/env python3
"""Measure the registered Regolith merge callbacks in genuine Rust76 applications."""
import argparse
import json
from pathlib import Path
import platform
import random
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import DEFAULT, PUBLIC

HISTORICAL = ("stock","borrowed-rust","native-rust","c-parent","c-extent","c-both","c-hand","c-certified")
SHAPES = [("full",n,0) for n in (0,1,4,16,64,256,1024)]
SHAPES += [(call,n,trim) for call in ("fold","touch-miss") for n,trim in ((1,0),(64,0),(256,0),(64,-1))]


def grade(role, root, oracle, extended):
    executables = [("vive_vectors_measure","grade")]
    if extended:
        executables.extend((("vive_vectors_deep","deep"),("vive_vectors_tall","tall"),
                            ("vive_vectors_alloc","alloc"),("vive_full_alloc","full-alloc")))
    results = {}
    for name, boundary in executables:
        expected = boundary + ".txt"
        if boundary in ("alloc","full-alloc") and role != "stock":
            original = role if role in ("c-parent","c-certified","c-extent","c-both","c-hand","native-rust") else (
                "native-rust" if role == "borrowed-rust" else "c-both" if role == "after-fields" else "c-certified")
            expected = original + "-" + expected
        observed = subprocess.check_output([root/name])
        if observed != oracle.extractfile(expected).read():
            raise AssertionError((role,boundary,"complete output differs"))
        results[boundary] = {"lines":len(observed.splitlines()),"bytes":len(observed)}
    if extended and (root/"storage").is_file():
        tested = subprocess.check_output([root/"storage","vectors::","--test-threads=1"],text=True)
        if "6 passed; 0 failed" not in tested: raise AssertionError((role,tested))
        results["upstream_vector_tests"] = 6
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--products", type=Path, default=DEFAULT/"products")
    p.add_argument("--arm", action="append", choices=sorted(set((*HISTORICAL,*PUBLIC))))
    p.add_argument("--historical",action="store_true",help="select the eight archived full releases")
    p.add_argument("--original",action="store_true",help="all fifteen original workloads and nineteen blocks")
    p.add_argument("--full-grade",action="store_true",help="also grade the 8,192 deep and 2,048 tall graphs and both allocation observers")
    p.add_argument("--case",action="append",help="e.g. full/1024/0")
    p.add_argument("--cpu",type=int)
    p.add_argument("--seed",type=int,default=82999)
    p.add_argument("--rounds",type=int)
    p.add_argument("--calls",type=int)
    p.add_argument("--check-only",action="store_true")
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    products=args.products.resolve()
    roles=args.arm or (HISTORICAL if args.historical else ("stock","before","after","cpp"))
    with tarfile.open(HERE/"oracles.tar.xz") as oracle:
        grades={role:grade(role,products/role,oracle,args.original or args.full_grade) for role in roles}
    shapes=SHAPES if args.original else [("touch-miss",64,0),("fold",64,0),("full",64,0),("full",1024,0)]
    if args.case:
        shapes=[s for s in SHAPES if "/".join(map(str,s)) in args.case]
        if len(shapes)!=len(set(args.case)):p.error("unknown registered callback")
    rounds=1 if args.check_only else args.rounds or (19 if args.original else 3)
    rng=random.Random(args.seed)
    rows=[]
    for block in range(rounds):
        order=list(shapes)
        rng.shuffle(order)
        for call,n,trim in order:
            jobs=list(roles)
            rng.shuffle(jobs)
            answers=set()
            full_count=max(90,18000//max(1,n//2)) if call=="full" else max(6000,80000//max(1,n//8))
            count=args.calls or (full_count if args.original else 96 if call=="full" else 1024)
            for arm in jobs:
                command=[products/arm/"vive_vectors_measure",call,str(n),str(trim),str(count)]
                if args.cpu is not None:command=["taskset","-c",str(args.cpu),*command]
                ns,reps,answer=map(int,subprocess.check_output(command,text=True).split())
                if reps!=count:raise AssertionError((arm,reps,count))
                answers.add(answer)
                row={"block":block,"arm":arm,"call":call,"records":n,"trim":trim,"reps":reps,"answer":answer}
                if not args.check_only:row["ns"]=ns
                rows.append(row)
            if len(answers)!=1:raise AssertionError((call,n,trim,answers))
    report={"source":json.loads((products/"source.json").read_text()) if (products/"source.json").is_file()
            else {"kind":"archived original complete releases"},"platform":platform.platform(),
            "seed":args.seed,"rounds":rounds,"cpu":args.cpu,"grades":grades,"rows":rows}
    if args.out:args.out.write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(len(roles),"applications,",len(shapes),"real callbacks,",len(rows),"observations")


if __name__=="__main__":
    main()
