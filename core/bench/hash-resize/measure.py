"""Compare reserve and shrink in complete, ownership-matched hash table lifecycles."""
import argparse
import csv
from itertools import product
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"hash-storage"))
from client import CORE, prepare, prepare_owners
sys.path.insert(0,str(HERE.parent/"owned-vector"))
from paired_lifecycle import ARMS, LAYOUTS, SIZES, build, check, measure, write_ratios

KINDS={"map_word":False,"map_owner":True,"set_word":False,"set_owner":True}
MODES=range(7)


def model(kind,n,mode):
    holes=(n+1)//2 if mode in (2,3,4) else 0
    live=n-holes
    return ((7*33+live)*33+1)*33+live, n+(holes if kind=="set_owner" else 0)


def source(tmp,kind):
    family,payload=kind.split("_")
    owned=payload=="owner"
    ty=("<word,"+payload+">") if family=="map" else "<"+payload+">"
    src=(prepare_owners if owned else prepare)(tmp,family)
    values=dict(KIND=kind,TABLE=("HashMap" if family=="map" else "HashSet")+ty,
                FILL="fill_owners" if owned else "put_range",CUT="cut_owners" if owned else "remove_range")
    values.update({k:family+"_"+op+ty for k,op in
                   (("INIT","init"),("CAP","capacity_ref"),("LEN","len"),("RESERVE","reserve"),
                    ("FIT","shrink_to_fit"),("SHRINK","shrink_to"))})
    text=(HERE/"lifecycle.vive.in").read_text()
    for k,v in values.items():text=text.replace("@"+k+"@",v)
    (tmp/"workload.vive").write_text(src.read_text()+"\n"+text)
    shutil.copyfile(HERE/"clock.rs",tmp/"clock.rs")


def backings(kind,mode,arm):
    stores=2 if arm=="vive" and kind.startswith("set_") else 1
    if mode==1:
        return (stores*2 if arm=="vive" else 1,0)
    return (stores*(2 if mode in (2,3,4) else 1),0)


def controls(out):
    out.mkdir(parents=True)
    env={}
    for kind,owned in KINDS.items():
        src=out/(kind+"-source");src.mkdir();source(src,kind)
        files=out/kind;files.mkdir()
        env[kind]=build(files,src,{kind:owned})
        check(files,src,{kind:owned},MODES,lambda n,m:model(kind,n,m),kind,
              storage_counts=lambda n,m,arm:backings(kind,m,arm))
        for arm,layout in product(ARMS,LAYOUTS):
            name=kind+"-"+arm+"-"+layout;shutil.copy2(files/name,out/name)
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--cpu",type=int)
    args=parser.parse_args();out=args.out.resolve()
    controls(out)
    if args.cpu is not None:
        measure(out,args.cpu,list(product(KINDS,SIZES,MODES,LAYOUTS)),lambda k,n,m:model(k,n,m)[0],
                175,modes=ARMS,seed=809417,name="resize",per_arm_time=True)
        write_ratios(out,"resize")
