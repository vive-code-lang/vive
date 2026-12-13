"""Compare complete retained-backing hash table lifecycles with Rust 1.88."""
import argparse
from itertools import product
import json
import os
import shutil
import sys

from client import CORE,HERE,Path
sys.path.insert(0,str(HERE.parent/"owned-vector"))
from paired_lifecycle import ARMS,LAYOUTS,SIZES,build,check,measure,write_ratios

KINDS={"map_word":False,"set_word":False,"map_owner":True,"set_owner":True}
MODES=range(5)


def model(n,mode):
    first,next_=((n,n) if mode==2 else (n>>4,n>>4) if mode==3 else (0,0) if mode==4 else (n,0))
    after=first if mode==0 else 0
    h=7
    for item in (first,after,after+next_,1):
        h=(h*33+item)%(1<<64)
    return h,first+next_


def prepare(out,kind,*,clock=None):
    family,payload=kind.split("_")
    is_map=family=="map";owned=payload=="owner"
    types=("<word,"+payload+">") if is_map else "<"+payload+">"
    table=("HashMap" if is_map else "HashSet")+types
    setup=[]
    if is_map or not owned:setup.append("set key i")
    if owned:
        setup+=["xor tail i 90","owner.from item i tail else refused"]
    elif is_map:
        setup.append("xor word i 90")
    value="item" if owned else "word"
    setup.append(f"call {family}_insert_if_absent{types} table "+(("key "+value) if is_map else ("item" if owned else "key"))+" added else retained")
    recover=(["drop key"] if is_map or not owned else [])+(["drop "+value] if is_map or owned else [])
    values=dict(MODULE="owned_hash_"+family,TABLE=table,KIND=kind,INSERT="\n  ".join(setup),RECOVER="\n  ".join(recover),
                INIT=family+"_init"+types,LEN=family+"_len"+types,CLEAR=family+"_clear"+types,CAP=family+"_capacity"+types)
    # Both studies compile the same checked setup, observations and disposal.
    # The region study brackets only clear, including an empty bracket in mode zero.
    if clock:
        values["CLOCK_IMPORT"]="import "+os.path.relpath(clock,out)
        values["CLEAR_BODY"]=("  call clear_begin else bad\n  eq mode 0 -> ended clear\nclear:\n"
                              "  call @CLEAR@ table else bad\nended:\n  call clear_end else bad")
    else:
        values["CLOCK_IMPORT"]=""
        values["CLEAR_BODY"]="  eq mode 0 -> measure clear\nclear:\n  call @CLEAR@ table else bad"
    values["CLEAR_BODY"]=values["CLEAR_BODY"].replace("@CLEAR@",values["CLEAR"])
    src=(HERE/"lifecycle.vive.in").read_text()
    for k,v in values.items():src=src.replace("@"+k+"@",v)
    out.mkdir()
    (out/"workload.vive").write_text(src.replace("../../std/",os.path.relpath(CORE/"std",out)+"/"))
    shutil.copyfile(HERE/"clock.rs",out/"clock.rs")


def controls(out):
    out.mkdir(parents=True)
    env={}
    for kind,owned in KINDS.items():
        src=out/(kind+"-source");prepare(src,kind)
        files=out/kind;files.mkdir()
        env[kind]=build(files,src,{kind:owned})
        check(files,src,{kind:owned},MODES,model,kind,
              storage_counts=lambda n,m,arm:(2 if kind.startswith("set_") and arm=="vive" else 1,0))
        for arm,l in product(ARMS,LAYOUTS):
            name=f"{kind}-{arm}-{l}";shutil.copy2(files/name,out/name)
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--cpu",type=int);ap.add_argument("--target-ms",type=int,default=175);args=ap.parse_args()
    dest=args.out.resolve()
    controls(dest)
    if args.cpu is not None:
        measure(dest,args.cpu,list(product(KINDS,SIZES,MODES,LAYOUTS)),lambda k,n,m:model(n,m)[0],
                args.target_ms,modes=ARMS,seed=809243,name="hash",per_arm_time=True)
        write_ratios(dest,"hash")
