#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay held and released previous-frame QTRLE packet decode through the registered AVCodec."""
import argparse
import importlib.util
import io
import json
import os
from pathlib import Path
import random
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zlib

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(HERE))
from host import activity,host,idle_enough,ticks

WINNER="46744decd"
FIRST="e0ef85cc40af98180965efd6a411c82dcdf320e7"
ARMS={"first":("stock","baseline","cached","packed"),"selected":("stock","baseline","overlap","stripe")}


def stage(source):
    names=["ports/ffmpeg/qtrle.vive","ports/ffmpeg/qtrle_check.py","ports/ffmpeg/qtrle_timing.py",
           "ports/ffmpeg/results/qtrle/opt/prepare.py","ports/ffmpeg/results/qtrle/opt/one-read.patch",
           "ports/ffmpeg/results/qtrle/opt/overlap.patch","ports/ffmpeg/results/qtrle/opt/packed-repeat.patch",
           "ports/ffmpeg/upstream","ports/ffmpeg/reference.py","core/runtime"]
    data=subprocess.check_output(["git","-C",ROOT,"archive",WINNER,*names])
    source.mkdir(parents=True,exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:tar.extractall(source,filter="data")
    (source/"baseline.vive").write_bytes(subprocess.check_output(["git","-C",ROOT,"show",FIRST+":ports/ffmpeg/qtrle.vive"]))


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def registered_driver(source,build,dest,archive,cc):
    conf=dict(line.split("=",1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
              if "=" in line and not line.startswith("#"))
    args=[cc,"-std=c11","-O3","-I",build,"-I",build/"src",source/"ports/ffmpeg/upstream/qtrle_timing.c",
          build/"libavcodec/libavcodec.a",build/"libavutil/libavutil.a"]
    for lib in ("avcodec","avutil"):
        args.extend(shlex.split(conf["EXTRALIBS-"+lib]))
    if archive:args[args.index("-lvive_qtrle")]=archive
    subprocess.run([*args,"-o",dest],check=True)


def build(a):
    if not (a.sources/"baseline.vive").is_file():stage(a.sources)
    port=a.sources/"ports/ffmpeg";sys.path.insert(0,str(port))
    from qtrle_timing import prepare
    import qtrle_build
    opt=port/"results/qtrle/opt";builder=module("original_qtrle_controls",opt/"prepare.py")
    work=a.cache;work.mkdir(parents=True,exist_ok=True)
    for role in ("stock","vive"):
        if not (work/role/"ffmpeg").is_file():
            qtrle_build.build(work,a.archive,role,a.native_c,a.cc,a.jobs)
    # All checked clients reuse the same registered FFmpeg machine code. Only their two RGB24 exports differ.
    sources=work/"control-source";sources.mkdir(exist_ok=True)
    selected=port/"qtrle.vive";baseline=a.sources/"baseline.vive"
    paths={"baseline":baseline,"stripe":selected}
    for arm,base,patch in (("cached",baseline,"one-read.patch"),("packed",sources/"cached.vive","packed-repeat.patch"),
                           ("overlap",selected,"overlap.patch")):
        target=sources/(arm+".vive");shutil.copyfile(base,target)
        subprocess.run(["patch","-s",target,opt/patch],check=True);paths[arm]=target
    guards={}
    from qtrle_check import Direct
    for role in ("stock","baseline","cached","packed","overlap","stripe"):
        archive=None
        if role!="stock":
            link=work/"controls"/role/"link";link.mkdir(parents=True,exist_ok=True);objects=[]
            for name in ("qtrle_rgb24","qtrle_rgb24_pass"):
                c=link/(name+".c");obj=c.with_suffix(".o")
                with c.open("wb") as f:subprocess.run([a.native_c,"export",paths[role],name,"vive_"+name],stdout=f,check=True)
                subprocess.run([a.cc,"-std=c11","-O3","-fPIC","-I",a.core/"runtime","-c",c,"-o",obj],check=True)
                objects.append(obj)
            archive=link/"libvive_qtrle.a";subprocess.run(["ar","rcs",archive,*objects],check=True)
            with tempfile.TemporaryDirectory() as td:
                guards[role]=builder.boundaries(Direct(link.parent,Path(td)))
        registered_driver(a.sources,work/("stock" if role=="stock" else "vive"),work/("driver-"+role),archive,a.cc)
    receipt=prepare(work,work/"bench")
    receipt.update({"source_revision":WINNER,"baseline_revision":FIRST,"guards_per_checked_arm":guards})
    (work/"qualified.json").write_text(json.dumps(receipt,indent=2)+"\n")


def run(a,work,metadata):
    sys.path.insert(0,str(a.sources/"ports/ffmpeg"))
    from qtrle_timing import images
    qual=json.loads((a.cache/"qualified.json").read_text())
    roles=list(ARMS[a.mode]);random.Random(a.seed).shuffle(roles);cells=[]
    sibling=metadata.get("siblings",[])
    for case in qual["traces"]:
        profile=case["profile"];width=case["width"];height=case["height"]
        trace=a.cache/"bench"/f"{profile}-{width}.trace";frames,first,_=images(profile,width,height)
        expected=b"".join(frames[first:])*2
        middle=3*((height//3)*width+width//3)
        witness=0
        for _ in range(a.cycles):
            for frame in frames[first:]:
                sample=(frame[0]<<16)+(frame[middle+1]<<8)+frame[-1]
                witness=(65599*witness+sample)&((1<<64)-1)
        for hold in (0,1):
            for role in roles:
                output=work/"qualification.rgb"
                result=subprocess.check_output([a.cache/("driver-"+role),trace,str(hold),"2","qualify",output],text=True)
                ns,count,value=map(int,result.split())
                if ns or count!=2*case["packets_per_cycle"] or value!=case["qualification_sum"] or output.read_bytes()!=expected:
                    raise ValueError(f"registered output differs for {role}/{profile}/{width}/hold={hold}")
            record={"profile":profile,"width":width,"height":height,"hold_previous":bool(hold),
                    "checked_frames_per_arm":2*case["packets_per_cycle"],"checked_bytes_per_arm":len(expected),
                    "output_crc32":f"{zlib.crc32(expected):08x}","samples":[],"groups":[]}
            block=0
            while block<a.rounds:
                rotation=(block//2)%len(roles);order=roles[rotation:]+roles[:rotation]
                if block%2:order=order[::-1]
                before=ticks(sibling);samples=[]
                for rank,role in enumerate(order):
                    start=time.perf_counter_ns()
                    result=subprocess.check_output([a.cache/("driver-"+role),trace,str(hold),str(a.cycles),"time","-"],text=True)
                    wall=time.perf_counter_ns()-start
                    ns,count,value=map(int,result.split())
                    if count!=a.cycles*case["packets_per_cycle"] or value!=witness:
                        raise ValueError(f"registered frame witness differs for {role}/{profile}/{width}/hold={hold}")
                    samples.append({"round":block,"rank":rank,"arm":role,"decoder_ns":ns,"process_wall_ns":wall,"frames":count,"pixel_sum":value})
                busy=activity(before,ticks(sibling));accepted=idle_enough(busy,a.sibling_idle_floor)
                record["groups"].append({"round":block,"accepted":accepted,"siblings":busy,"order":order,
                                         "rejected_samples":[] if accepted else samples})
                if accepted:record["samples"].extend(samples);block+=1
                if len(record["groups"])>a.rounds*5+8:raise RuntimeError("sibling remained busy during registered QTRLE")
            cells.append(record)
    return {"mode":a.mode,"rounds":a.rounds,"seed":a.seed,"cycles":a.cycles,"host":metadata,
            "source_revision":WINNER,"baseline_revision":FIRST,"upstream_revision":qual["upstream_revision"],
            "guards_per_checked_arm":qual["guards_per_checked_arm"],"cases":cells,
            "warm_decoder_ns":sum(r["decoder_ns"] for c in cells for r in c["samples"]),
            "timed_process_wall_ns":sum(r["process_wall_ns"] for c in cells for r in c["samples"]),
            "boundary":"One installed AVCodec thread sends and receives resident stock-encoded packets, samples three pixels, and retains or releases the previous output frame. Setup, packet I/O, priming and one warm cycle precede the native interval."}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("stage","build","first","selected"))
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_QTRLE","/tmp/vive-video-products/qtrle")))
    p.add_argument("--sources",type=Path)
    p.add_argument("--native-c",type=Path)
    p.add_argument("--core",type=Path,default=ROOT/"core")
    p.add_argument("--archive",type=Path)
    p.add_argument("--cc",default="clang")
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--cpu",type=int)
    p.add_argument("--rounds",type=int,default=2)
    p.add_argument("--cycles",type=int,default=4)
    p.add_argument("--seed",type=int,default=2400811)
    p.add_argument("--sibling-idle-floor",type=float,default=.90)
    p.add_argument("--artifacts",type=Path)
    a=p.parse_args();a.cache=a.cache.resolve();a.sources=(a.sources or a.cache/"sources").resolve()
    if a.mode=="stage":stage(a.sources);return
    if a.mode=="build":
        if not a.native_c or not a.archive:p.error("build requires --native-c and --archive")
        a.archive=a.archive.resolve();a.native_c=a.native_c.resolve();os.environ["CC"]=a.cc;build(a);return
    if a.rounds<0 or a.cycles<1:p.error("rounds must be nonnegative and cycles positive")
    metadata=host(a.cpu,a.cc)
    if a.cpu is not None:os.sched_setaffinity(0,{a.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-qtrle-") as td:
        work=(a.artifacts or Path(td)).resolve();work.mkdir(parents=True,exist_ok=True)
        start=time.perf_counter_ns();report=run(a,work,metadata);report["receiver_wall_ns"]=time.perf_counter_ns()-start
        text=json.dumps(report,indent=2)+"\n";(work/"report.json").write_text(text);print(text,end="")

if __name__=="__main__":main()
