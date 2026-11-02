#!/usr/bin/env python3
"""Run integer FIR calls or complete registered libswresample streams."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import re
import statistics
import sys
import tarfile
import tempfile

from build import build, observed
from prepare import DEFAULT_COMPILERS, ffmpeg_sdk, historical_compilers
from scoped_audio import DIRECT, HERE, HISTORICAL, ROOT, STREAMS, application, dump, run

sys.path.insert(0,str(ROOT))
from benchmarks.measure import median_interval


def goldens(built, work, count):
    original=work/"original-pcm";original.mkdir(exist_ok=True)
    with tarfile.open(HERE/"fixtures/stream-pcm.tar.xz")as archive:
        archive.extractall(original,filter="data")
    if count==48000:
        return original,{}
    dest=work/"prefix-pcm";dest.mkdir(exist_ok=True)
    checks={}
    for bits,taps,linear in STREAMS:
        key=f"{bits}-{taps}-{linear}";gold=dest/(key+".pcm")
        record=json.loads(run([built/f"stream-{count}/stock",bits,taps,linear,1,gold]))
        samples=record["frames"];unit=bits//8
        # A shortened stream flushes at a different boundary. Check the interior
        # against the original stream and every flushed sample against stock.
        interior=samples-taps-2
        short=gold.read_bytes();full=(original/(key+".pcm")).read_bytes()
        for channel in range(2):
            lo=channel*samples*unit; start=channel*44100*unit
            if short[lo:lo+interior*unit] != full[start:start+interior*unit]:
                raise ValueError(f"{key} differs from the original PCM inside the FIR window")
        checks[key]={"frames":samples,"original_prefix_frames_per_plane":interior}
    return dest,checks


def case_command(mode, built, gold, count, name, role, iterations):
    if mode=="stream":
        return [built/f"stream-{count}"/role,*name.split("-"),1,gold/(name+".pcm")]
    opt,shape=name.split("/",1)
    return [built/"direct","swr_fir_integer",HERE/"fixtures"/("swr_fir_integer-"+shape+".bin"),
            iterations,0,built/opt/(role+".so")]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("stream","direct"))
    p.add_argument("--sdk",type=Path,default=os.getenv("FFMPEG_SDK"),help="configured FFmpeg 8.1.1 static build")
    p.add_argument("--ffmpeg-source",type=Path,help="FFmpeg 8.1.1 sources (defaults to SDK/src)")
    p.add_argument("--compilers", type=Path, default=DEFAULT_COMPILERS, help="cached original compilers and runtime headers")
    p.add_argument("--application",type=Path)
    p.add_argument("--before-core", type=Path, default=os.getenv("VIVE_CORE_BEFORE"))
    p.add_argument("--after-core", type=Path, default=ROOT / "core")
    p.add_argument("--built",type=Path,help="reuse linked products")
    p.add_argument("--original",action="store_true",help="44,100 output frames or both original compiler optimization levels")
    p.add_argument("--blocks",type=int,default=6)
    p.add_argument("--seed",type=int,default=20261102)
    p.add_argument("--jobs",type=int,default=1,help="independent instruction observers")
    p.add_argument("--events",choices=("time","instructions","callbacks","all"),default="time")
    p.add_argument("--out",type=Path,default=Path(tempfile.gettempdir())/"vive-affine-fir")
    args=p.parse_args()
    work=args.out.resolve();work.mkdir(parents=True,exist_ok=True)
    built=args.built.resolve() if args.built else work/"build"
    if args.built is None:
        if compiler_root(args.compilers) != args.compilers:
            built = built / "source-reissues" / "affine-audio"
        cores={name:path.resolve() for name,path in (("before",args.before_core),("after",args.after_core or ROOT/"core"))if path}
        if args.sdk:
            sdk=args.sdk.resolve();src=(args.ffmpeg_source or sdk/"src").resolve()
        else:
            sdk,src=ffmpeg_sdk(work,args.ffmpeg_source,args.jobs)
        compilers = historical_compilers(args.compilers, args.jobs)
        build(sdk, src, application(work, args.application), cores, compilers, built)
    meta=json.loads((built/"build.json").read_text())
    roles=[*HISTORICAL,*meta["frozen_roles"]]
    if args.mode=="stream":roles.append("stock")
    count=48000 if args.original else 2048
    gold,prefix=goldens(built,work,count)if args.mode=="stream"else (None,{})
    cases=["-".join(map(str,c))for c in STREAMS]if args.mode=="stream"else [
        opt+"/"+case for opt in (("O2","O3")if args.original else ("O3",))for case in DIRECT]
    rec={"mode":args.mode,"roles":roles,"seed":args.seed,"blocks":args.blocks,
         "input_frames":count if args.mode=="stream"else None,
         "outputs_per_callback":128 if args.mode=="direct"else None,"prefix_checks":prefix}
    if args.events in ("time","all"):
        rng=random.Random(args.seed);order=[(case,block)for case in cases for block in range(args.blocks)];rng.shuffle(order)
        samples=defaultdict(list)
        for case,block in order:
            arms=list(roles);rng.shuffle(arms)
            row={"block":block,"order":arms,"arms":{}}
            for role in arms:
                cmd=case_command(args.mode,built,gold,count,case,role,32)
                r=json.loads(run(cmd));row["arms"][role]={k:v for k,v in r.items()if k!="role"}
            samples[case].append(row)
        summary={}
        for name,rows in samples.items():
            entry={"median_cpu_ns":{role:statistics.median(row["arms"][role]["cpu"]/(32 if args.mode=="direct"else 1)
                                                             for row in rows)for role in roles},
                   "paired":{}}
            for numerator,denominator in (("production","parent"),("null","production"),("vive","rust"),("vive","cpp"),
                                          ("production","stock"),("after","before"),("after","cpp"),("after","rust"),("after","stock")):
                if numerator not in roles or denominator not in roles:continue
                for event in ("cpu","wall"):
                    values=[row["arms"][numerator][event]/row["arms"][denominator][event]for row in rows]
                    entry["paired"][numerator+"/"+denominator+"/"+event]={"median":statistics.median(values),"interval95":median_interval(values)}
            summary[name]=entry
        rec.update(samples=samples,summary=summary)
    if args.events in ("instructions","all"):
        def count_event(pair):
            name,role=pair
            profile=work/(name.replace("/","-")+"-"+role+".callgrind")
            cmd=case_command(args.mode,built,gold,count,name,role,3)
            result=json.loads(run(["valgrind","--tool=callgrind","--quiet","--instr-atstart=no",
                                   "--callgrind-out-file="+str(profile),*cmd]))
            return {"case":name,"role":role,"guest_instructions":int(re.search(r"^totals: (\d+)$",profile.read_text(),re.M)[1]),"result":result}
        with ThreadPoolExecutor(args.jobs) as pool:
            rec["counts"]=list(pool.map(count_event,[(case,role) for case in cases for role in roles if role!="null"]))
    if args.events in ("callbacks","all") and args.mode=="stream":
        if not (built/"observed/production-48000").exists():
            observed(built)
        traces=[]
        for bits,taps,linear in STREAMS:
            key=f"{bits}-{taps}-{linear}"
            for role in ["production",*meta["frozen_roles"]]:
                path=work/(key+"-"+role+".trace");path.write_text("")
                result=json.loads(run([built/"observed"/(role+"-"+str(count)),bits,taps,linear,1,gold/(key+".pcm")],
                                      env=os.environ|{"VIVE_SWR_TRACE":str(path)}))
                rows=[list(map(int,s.split()))for s in path.read_text().splitlines()]
                samples=sum(r[2] for r in rows)
                if any(r[12]!=1 for r in rows) or samples!=2*result["frames"]:
                    raise ValueError(f"{key} has incomplete checked plane callbacks")
                traces.append({"case":key,"role":role,"calls":len(rows),"samples":samples,"output_frames":result["frames"]})
        rec["callbacks"]=traces
    dump(work/"result.json",rec);print(work/"result.json")


if __name__=="__main__":
    main()
