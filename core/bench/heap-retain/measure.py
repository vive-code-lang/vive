"""Compare complete checked heap retain lifetimes with stock Rust."""
import argparse
from functools import cache
from itertools import product
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(HERE.parent/"owned-vector"))
from paired_lifecycle import ARMS, LAYOUTS, SIZES, build, check, measure, write_ratios

KINDS = {"retain_word": False, "retain_owner": True}
MODES = range(6)
SEED = 810051


@cache
def model(n, mode):
    count, peak = 0, 0
    for i in range(n):
        value = (i*2654435761+97) % 2**64
        if (True,True,False,value&1==0,value&63!=0,value&63==0)[mode]:
            count += 1
            peak = max(peak,value)
    return (count*33+peak) % 2**64, n


def controls(out):
    out.mkdir(parents=True)
    env = {}
    for kind,owned in KINDS.items():
        src, dest = out/(kind+"-source"), out/kind
        src.mkdir()
        dest.mkdir()
        shutil.copy2(HERE/"workload.vive",src/"workload.vive")
        shutil.copy2(HERE/"clock.rs",src/"clock.rs")
        env[kind] = build(dest,src,{kind:owned})
        check(dest,src,{kind:owned},MODES,model,kind)
        for arm,layout in product(ARMS,LAYOUTS):
            name=f"{kind}-{arm}-{layout}"
            shutil.copy2(dest/name,out/name)
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--cpu",type=int)
    args = p.parse_args()
    out = args.out.resolve()
    controls(out)
    if args.cpu is not None:
        measure(out,args.cpu,list(product(KINDS,SIZES,MODES,LAYOUTS)),lambda k,n,m:model(n,m)[0],
                175,modes=ARMS,seed=SEED,name="retain",per_arm_time=True)
        write_ratios(out,"retain")
