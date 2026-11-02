#!/usr/bin/env python3
"""Count instructions and branches inside each original public record call."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from prepare import CACHE, FIELDS
from run import LEAF, record_shapes

CASES = (("last_field",4096,"early"),("root_partial",4096,"short-second"),
         ("last_record",4096,"fit"),("links",64,"fit"),("links",64,"short-first"))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache",type=Path,default=CACHE)
    p.add_argument("--profile",choices=("tails","remainders"),default="remainders")
    p.add_argument("--case",action="append")
    p.add_argument("--calls",type=int,default=64)
    p.add_argument("--cpu",type=int)
    p.add_argument("--artifacts",type=Path)
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    cases = CASES
    if args.case:
        requested = set(args.case)
        cases = [(name, count, tail) for name, count, tail, _ in record_shapes("leaf", args.profile, ("generic",))
                 if f"{name}/{count}/{tail}" in requested]
        if len(cases) != len(requested):
            p.error("unknown marked shape")
    timer=args.cache.resolve()/"leaf/generic"/args.profile
    roots=("links",*FIELDS)
    records=[]
    with tempfile.TemporaryDirectory(prefix="vive-record-ir-") as temporary:
        dest=(args.artifacts or Path(temporary)).resolve()
        dest.mkdir(parents=True,exist_ok=True)
        for name,n,tail in cases:
            answers=set()
            for index,(role,alias) in enumerate(zip(LEAF[args.profile],("base","room","opt","rust","cpp"))):
                symbol=alias+"_"+name
                file=dest/f"{args.profile}-{role}-{name}-{n}-{tail}.callgrind"
                command=["valgrind","--tool=callgrind","--collect-atstart=no","--branch-sim=yes",
                         "--toggle-collect="+symbol,"--callgrind-out-file="+str(file),
                         "--log-file="+str(file)+".log",timer,str(index),str(roots.index(name)),str(n),tail,str(args.calls)]
                if args.cpu is not None:command=["taskset","-c",str(args.cpu),*command]
                _,calls,answer=map(int,subprocess.check_output(command,text=True).split())
                if calls!=args.calls:raise AssertionError((role,calls,args.calls))
                answers.add(answer)
                lines=file.read_text().splitlines()
                events=next(s.split()[1:]for s in lines if s.startswith("events:"))
                totals=next([int(x)for x in s.split()[1:]]for s in reversed(lines)if s.startswith("totals:"))
                counters={e:(totals[i]if i<len(totals)else 0)for i,e in enumerate(events)}
                if not counters["Ir"]:raise AssertionError((symbol,"empty collection"))
                records.append({"arm":role,"symbol":symbol,"records":n,"tail":tail,"calls":calls,"answer":answer,
                                "events":counters,"per_call":{key:value/calls for key,value in counters.items()}})
            if len(answers)!=1:raise AssertionError((name,n,tail,answers))
    if args.out:args.out.write_text(json.dumps(records,indent=2)+"\n")
    print(len(records),"marked generic x86-64 call counts")


if __name__=="__main__":
    main()
