#!/usr/bin/env python3
"""Measure the checked tap loop with width and byte order specialized independently."""
import argparse
import itertools
import json
from pathlib import Path
import random
import re
import shutil
import statistics
import sys
import tempfile

from build import ALIAS
from scoped_audio import DIRECT, HERE, ROOT, application, dump, export, run, unified_application
sys.path.insert(0,str(ROOT))
from benchmarks.measure import median_interval


def specialize(program, fields):
    if not fields:return program
    pattern=r"^private proc swr_int_dot .*?^end\n"
    match=re.search(pattern,program,re.M|re.S)
    header,body=match[0].split("\n",1)
    values={"unit":(2,4),"big":(0,1)}
    combinations=list(itertools.product(*(values[field]for field in fields)))
    label=lambda pairs: "mode_"+"_".join(field+str(value)for field,value in pairs)
    leaves={pair:label(zip(fields,pair))for pair in combinations}
    branches=[]
    if len(fields)==1:
        first,second=combinations
        branches.append(f"  eq {fields[0]} {first[0]} -> {leaves[first]} {leaves[second]}")
    else:
        branches.append("  eq unit 2 -> width2 width4")
        for width in values["unit"]:
            branches.extend((f"width{width}:",f"  eq big 0 -> {leaves[(width,0)]} {leaves[(width,1)]}"))
    clones=[]
    for pair in combinations:
        name="swr_dot_"+leaves[pair];head=header.replace("swr_int_dot",name)
        code=body
        for field,value in zip(fields,pair):
            head=head.replace(" "+field+":word","");code=re.sub(r"\b"+field+r"\b",str(value),code)
        clones.append(head+"\n"+code)
        args=["src","bank","start","row","taps",*[f for f in ("unit","big")if f not in fields],"dot"]
        branches.extend((leaves[pair]+":","  call "+name+" "+" ".join(args)+" ?","  return ok"))
    replacement="\n".join(clones+[header,*branches,"end",""])
    return program[:match.start()]+replacement+program[match.end():]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core",type=Path,default=ROOT/"core");p.add_argument("--application",type=Path)
    p.add_argument("--original",action="store_true",help="all 16 stored callback frames")
    p.add_argument("--blocks",type=int,default=6);p.add_argument("--seed",type=int,default=20261102)
    p.add_argument("--events",choices=("time","instructions","both"),default="both")
    p.add_argument("--out",type=Path,default=Path(tempfile.gettempdir())/"vive-integer-fir-modes")
    args=p.parse_args();work=args.out.resolve();work.mkdir(parents=True,exist_ok=True);core=args.core.resolve()
    app=unified_application(application(work,args.application),work)
    source=app/"ports/ffmpeg/swresample";program=(source/"integer.vive").read_text()
    shutil.copyfile(source/"clock.vive",work/"clock.vive")
    roles={"dynamic":(),"width":("unit",),"endian":("big",),"width-endian":("unit","big")}
    run(["clang","-O2",HERE/"sources/direct.c","-ldl","-o",work/"direct"])
    for role,fields in roles.items():
        src=work/(role+".vive");unit=work/(role+".c");src.write_text(specialize(program,fields))
        unit.write_text(export(core/".lake/build/bin/nativeC",src,"swr_fir_integer","vive_swr_fir_integer",app/"core/std")+ALIAS)
        run(["clang","-O3","-march=x86-64","-std=c11","-fPIC","-I",core/"runtime","-shared",unit,"-o",work/(role+".so")])
    cases=DIRECT if args.original else ("16-0-0-16","32-1-1-64")
    record={"application":str(app),"roles":list(roles),"cases":{},"seed":args.seed,"blocks":args.blocks}
    rng=random.Random(args.seed)
    for case in cases:
        rows=[];counts={}
        def cmd(role,n):return [work/"direct","swr_fir_integer",HERE/"fixtures"/("swr_fir_integer-"+case+".bin"),n,0,work/(role+".so")]
        if args.events in ("instructions","both"):
            for role in roles:
                profile=work/(case+"-"+role+".callgrind")
                result=json.loads(run(["valgrind","--tool=callgrind","--quiet","--instr-atstart=no",
                                      "--callgrind-out-file="+str(profile),*cmd(role,3)]))
                counts[role]={"guest_instructions":int(re.search(r"^totals: (\d+)$",profile.read_text(),re.M)[1]),
                              "calls":result["iterations"],"accepted":result["oks"]}
        if args.events in ("time","both"):
            for block in range(args.blocks):
                order=list(roles);rng.shuffle(order);arms={role:json.loads(run(cmd(role,32)))for role in order}
                rows.append({"block":block,"order":order,"arms":arms})
        comparisons={}
        if rows:
            for role in list(roles)[1:]:
                ratios=[row["arms"][role]["cpu"]/row["arms"]["dynamic"]["cpu"]for row in rows]
                comparisons[role]={"median":statistics.median(ratios),"interval95":median_interval(ratios)}
        record["cases"][case]={"counts":counts,"samples":rows,"over_dynamic_cpu":comparisons}
    dump(work/"result.json",record);print(work/"result.json")


if __name__=="__main__":
    main()
