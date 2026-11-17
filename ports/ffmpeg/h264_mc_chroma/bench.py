"""Pair H.264 decoder runs using the shared chroma motion compensation provider."""
import argparse
import datetime
import json
import itertools
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from h264_idct_bench import client

CASES=("baseline","high","high10","yuv422p10le-field","phases-yuv420p","phases-yuv420p14le",
       "complementary-yuv420p","complementary-yuv422p10le")


def elapsed(exe,stream,repeats):
    return tuple(map(int,subprocess.check_output([exe,"decode",stream,str(repeats)],text=True).split()))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    p.add_argument("--previous",type=Path,help="optional scalar implementation for paired comparison")
    p.add_argument("--streams",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--json",type=Path,required=True)
    p.add_argument("--cc",default="cc")
    p.add_argument("--cpu",type=int)
    p.add_argument("--pairs",type=int,default=12)
    p.add_argument("--target-ms",type=int,default=160)
    p.add_argument("--cases",nargs="+",default=CASES)
    a=p.parse_args()
    blocks=6 if a.previous else 2
    if a.pairs<4 or a.pairs%blocks: p.error("--pairs must include complete blocks of balanced arm orders")
    if a.cpu is not None: os.sched_setaffinity(0,{a.cpu})
    work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    builds=("stock","vive","previous") if a.previous else ("stock","vive")
    exes={key:work/key for key in builds}
    for key in exes:client(getattr(a,key).resolve(),exes[key],a.cc)
    repeats={}
    for n in a.cases:
        stream=a.streams/(n+".h264")
        pilot,_,_=elapsed(exes["stock"],stream,4)
        count=max(1,math.ceil(a.target_ms*4_000_000/pilot))
        # Refine once with a warmed, longer pilot before fixing the timed count.
        ns,_,_=elapsed(exes["stock"],stream,count)
        repeats[n]=max(1,math.ceil(a.target_ms*1_000_000*count/ns))
    rng=random.Random(264)
    permutations=list(itertools.permutations(exes))
    orders={n:permutations*(a.pairs//len(permutations)) for n in a.cases}
    for seq in orders.values():rng.shuffle(seq)
    rows=[]
    start=datetime.datetime.now(datetime.timezone.utc).isoformat()
    for i in range(a.pairs):
        batch=list(a.cases);rng.shuffle(batch)
        for n in batch:
            order=orders[n][i]
            results={key:elapsed(exes[key],a.streams/(n+".h264"),repeats[n]) for key in order}
            assert all(val[1:]==results["stock"][1:] for val in results.values())
            rows.append(dict(pair=i,case=n,order=order,frames=results["stock"][1],sample=results["stock"][2],
                             ns={key:v[0] for key,v in results.items()}))
    summary={}
    for n in a.cases:
        pairs=[row for row in rows if row["case"]==n]
        summary[n]=dict(fps={key:statistics.median(r["frames"]*1e9/r["ns"][key] for r in pairs) for key in exes})
        for ref in exes:
            if ref=="vive": continue
            ratios=[r["ns"]["vive"]/r["ns"][ref] for r in pairs]
            low,_,high=statistics.quantiles(ratios,n=4,method="inclusive")
            summary[n]["vive_over_"+ref]=statistics.median(ratios)
            summary[n]["iqr" if ref=="stock" else "iqr_previous"]=[low,high]
    report=dict(started_utc=start,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                system=platform.platform(),compiler=subprocess.check_output([a.cc,"--version"],text=True).splitlines()[0],
                cpu=a.cpu,pairs=a.pairs,target_ms=a.target_ms,repeats=repeats,summary=summary,rows=rows)
    a.json.write_text(json.dumps(report,indent=2)+"\n");print(json.dumps(summary,indent=2))


if __name__=="__main__":
    main()
