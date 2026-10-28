"""Measure full, partial and empty checked hash drains against Rust 1.88."""
import argparse
import json
from itertools import product
from pathlib import Path
import shutil
import sys

from subject import CORE,HERE,trace
sys.path.insert(0,str(HERE.parent/"owned-vector"))
from paired_lifecycle import ARMS, LAYOUTS, SIZES, build, check, measure, write_ratios

KINDS={"map_word":False,"map_owner":True,"set_word":False,"set_owner":True}
MODES=range(7)


def expected(kind,n,mode):
    first=0 if mode==6 else n
    holes=(n+1)//2 if mode==5 else 0
    live=first-holes
    take={2:n,3:16,4:n//2,5:n}.get(mode,0)
    read=min(take,live)
    refill=n//2 if mode==5 else 0
    total=live*live if mode==5 else live*(live-1)//2 if mode==2 else 0
    h=7
    for value in (live,read,1,total,live if mode==0 else refill):
        h=(h*33+value)%(1<<64)
    return h,first+refill+(holes if kind=="set_owner" else 0)


def controls(out):
    out.mkdir(parents=True)
    env={}
    for kind,owned in KINDS.items():
        src=out/(kind+"-source");src.mkdir()
        source=trace(src,kind.split("_")[0],owned,program="lifecycle")
        source.rename(src/"workload.vive")
        shutil.copyfile(HERE/"clock.rs",src/"clock.rs")
        files=out/kind;files.mkdir();env[kind]=build(files,src,{kind:owned})
        check(files,src,{kind:owned},MODES,lambda n,m:expected(kind,n,m),kind,
              storage_counts=lambda n,m,arm:(2 if kind.startswith("set_") and arm=="vive" else 1,0))
        for arm,layout in product(ARMS,LAYOUTS):
            f=f"{kind}-{arm}-{layout}";shutil.copy2(files/f,out/f)
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__);args.add_argument("--out",type=Path,required=True)
    args.add_argument("--cpu",type=int);a=args.parse_args();out=a.out.resolve()
    controls(out)
    if a.cpu is not None:
        measure(out,a.cpu,list(product(KINDS,SIZES,MODES,LAYOUTS)),lambda k,n,m:expected(k,n,m)[0],
                175,modes=ARMS,seed=809537,name="drain",per_arm_time=True)
        write_ratios(out,"drain")
