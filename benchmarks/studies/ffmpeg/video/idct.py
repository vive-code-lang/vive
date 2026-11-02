#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the installed H264DSP IDCT table and resident full-decoder comparison."""
import argparse
import ctypes
import gzip
import io
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zlib

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3];sys.path.insert(0,str(HERE))
from host import host,ticks,activity,idle_enough

SELECTED="756b32f86"
ORIGINAL="fba61b1fe"
DATA="c6014b6e7"
PREFIX="ports/ffmpeg/"


def stage(dest):
    files=[PREFIX+n for n in ("h264_idct.vive","h264_idct_bench.c","upstream/build.py",
           "upstream/h264_idct_build.py","upstream/h264_idct.patch","upstream/h264_idct_adapter.h",
           "upstream/h264_idct.h","upstream/qoi_upstream_check.py","upstream/qoi_build.py","reference.py")]
    dest.mkdir(parents=True,exist_ok=True)
    for revision,names in ((SELECTED,files+["core/runtime"]),(DATA,[PREFIX+"results/h264-idct/residuals.bin.gz",PREFIX+"results/h264-idct/streams"])):
        data=subprocess.check_output(["git","-C",ROOT,"archive",revision,*names])
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:archive.extractall(dest,filter="data")
    (dest/"original.vive").write_bytes(subprocess.check_output(["git","-C",ROOT,"show",ORIGINAL+":"+PREFIX+"h264_idct.vive"]))


def prepare(a):
    if not (a.sources/"original.vive").is_file():stage(a.sources)
    port=a.sources/PREFIX;up=port/"upstream";sys.path[:0]=[str(up),str(port)]
    from h264_idct_build import build
    from qoi_upstream_check import link_line
    for mode in ("stock","vive"):
        if not (a.cache/mode/"ffmpeg").is_file():
            build(a.cache,a.archive,mode,a.native_c,a.cc,a.jobs)
    controls=a.cache/"controls";controls.mkdir(exist_ok=True)
    selected=port/"h264_idct.vive";experimental=controls/"selected.vive"
    shutil.copyfile(selected,experimental)
    subprocess.run(["patch","-s","-p1","-i",HERE/"controls/h264-idct-experimental-dc.patch"],cwd=controls,check=True)
    paths={"original":a.sources/"original.vive","experimental":experimental,"selected":selected}
    guards={}
    for arm in ("stock","original","experimental","selected"):
        dir=a.cache/"products"/arm;dir.mkdir(parents=True,exist_ok=True)
        product=a.cache/("stock" if arm=="stock" else "vive");archive=None
        if arm!="stock":
            objects=[]
            for name in ("h264_idct_add","h264_idct_dc_add"):
                c=dir/(name+".c");obj=c.with_suffix(".o")
                with c.open("wb") as f:subprocess.run([a.native_c,"export",paths[arm],name,"vive_"+name],stdout=f,check=True)
                subprocess.run([a.cc,"-std=c11","-O3","-fPIC","-I",a.core/"runtime","-c",c,"-o",obj],check=True)
                objects.append(obj)
            archive=dir/"libvive_h264_idct.a";subprocess.run(["ar","rcs",archive,*objects],check=True)
            shared=dir/"idct.so";subprocess.run([a.cc,"-shared",*objects,"-o",shared],check=True)
            guards[arm]=0
            for name in ("vive_h264_idct_add","vive_h264_idct_dc_add"):
                f=getattr(ctypes.CDLL(str(shared)),name)
                f.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t,ctypes.c_uint64,ctypes.POINTER(ctypes.c_uint64)]
                f.restype=ctypes.c_bool
                for pixels,coeffs in ((15,32),(16,31)):
                    p=(ctypes.c_ubyte*16)(*range(16));b=(ctypes.c_ubyte*32)(*range(32));out=ctypes.c_uint64(0xdeadbeef)
                    if f(p,pixels,b,coeffs,4,ctypes.byref(out)) or bytes(p)!=bytes(range(16)) or bytes(b)!=bytes(range(32)) or out.value!=0xdeadbeef:
                        raise ValueError(f"short-view refusal differs for {arm}/{name}")
                    guards[arm]+=1
        link=link_line(product)
        if archive:link[link.index("-lvive_h264_idct")]=str(archive)
        cli=link.copy();cli[cli.index("ffmpeg_g")]=str(dir/"ffmpeg");subprocess.run(cli,cwd=product,check=True)
        obj=dir/"client.o";subprocess.run([a.cc,"-O3","-std=c11","-I",product,"-I",product/"src","-c",port/"h264_idct_bench.c","-o",obj],check=True)
        link=[arg for arg in link if not(arg.startswith("fftools/") and arg.endswith(".o"))]
        pos=link.index("ffmpeg_g");link[pos:pos+1]=[str(dir/"client"),str(obj)]
        subprocess.run(link,cwd=product,check=True)
    fixture=port/"results/h264-idct"
    raw=gzip.decompress((fixture/"residuals.bin.gz").read_bytes())
    (a.cache/"all-residuals.bin").write_bytes(raw)
    samples=[];counts={}
    for kind in (0,1):
        records=[raw[i:i+101] for i in range(0,len(raw),101) if raw[i]==kind];counts[str(kind)]=len(records)
        samples.extend(records[i*len(records)//min(512,len(records))] for i in range(min(512,len(records))))
    (a.cache/"sample-residuals.bin").write_bytes(b"".join(samples))
    (a.cache/"qualified.json").write_text(json.dumps({"checked_short_view_refusals":guards,"full_capture_records":counts,
        "timed_capture_records_per_kind":512,"original":ORIGINAL,"selected":SELECTED,
        "experimental":"retained experimental/packed-row.vive from packed-row-experiment.json"},indent=2)+"\n")


def run(a,work,meta):
    qual=json.loads((a.cache/"qualified.json").read_text());callback=a.mode=="callback"
    roles=["stock","portable","original","experimental","selected"] if callback else ["stock","original","selected"]
    random.Random(a.seed).shuffle(roles);cells=[]
    source=a.sources/PREFIX/"results/h264-idct/streams"
    for case in (("full","dc") if callback else ("baseline","high","high10")):
        def args(role,timed):
            product=a.cache/"products"/("stock" if role=="portable" else role)
            if callback:return [product/"client","kernel",a.cache/("sample-residuals.bin" if timed else "all-residuals.bin"),
                                str(int(case=="dc")),str(int(role=="portable")),str(a.batches if timed else 0)]
            return [product/"client","decode",source/(case+".h264"),str(a.repeats)]
        verified={}
        if callback:
            for role in roles:
                n=int(subprocess.check_output(args(role,False)))
                if n!=qual["full_capture_records"][str(int(case=="dc"))]:raise ValueError("incomplete captured H264DSP comparison")
                verified[role]=n
        else:
            expected=None;witness=None
            for role in roles:
                exe=a.cache/"products"/role/"ffmpeg";film=source/(case+".h264")
                data=subprocess.check_output([exe,"-nostdin","-v","error","-f","h264","-threads","1","-i",film,"-map","0:v:0",
                                              "-threads","1","-c:v","rawvideo","-fps_mode","passthrough","-f","rawvideo","pipe:1"])
                if expected is not None and data!=expected:raise ValueError(f"complete IDCT decoder output differs for {role}/{case}")
                expected=data;values=tuple(map(int,subprocess.check_output(args(role,False)).split()))
                if witness is not None and values[1:]!=witness:raise ValueError("IDCT frame witness differs")
                witness=values[1:];verified[role]={"bytes":len(data),"crc32":f"{zlib.crc32(data):08x}","frames":witness[0],"sum":witness[1]}
        cell={"case":case,"verified":verified,"samples":[],"groups":[]};block=0
        while block<a.rounds:
            rot=block//2%len(roles);order=roles[rot:]+roles[:rot]
            if block%2:order=order[::-1]
            before=ticks(meta.get("siblings",[]));samples=[]
            for rank,role in enumerate(order):
                start=time.perf_counter_ns();values=tuple(map(int,subprocess.check_output(args(role,True)).split()))
                if callback and values[1]!=128*a.batches or not callback and values[1:]!=witness:
                    raise ValueError("timed IDCT block/frame witness differs")
                samples.append({"round":block,"rank":rank,"arm":role,"elapsed_ns":values[0],"items":values[1],
                                "process_wall_ns":time.perf_counter_ns()-start})
            busy=activity(before,ticks(meta.get("siblings",[])));accepted=idle_enough(busy,a.sibling_idle_floor)
            cell["groups"].append({"round":block,"order":order,"siblings":busy,"accepted":accepted,
                                   "rejected_samples":[] if accepted else samples})
            if accepted:cell["samples"].extend(samples);block+=1
            if len(cell["groups"])>a.rounds*5+8:raise RuntimeError("sibling remained busy during registered H264DSP")
        cells.append(cell)
    return {"profile":"idct-"+a.mode,"seed":a.seed,"rounds":a.rounds,"host":meta,"cases":cells,"qualification":qual,
            "batches":a.batches,"decoder_repeats":a.repeats,"warm_operation_ns":sum(r["elapsed_ns"] for c in cells for r in c["samples"]),
            "boundary":"The original H264DSP timer restores 128 captured blocks outside each timed batch and calls the installed function pointer. The full decoder timer preloads original packets and includes opening, sending, receiving, draining and closing each decoder."}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("mode",choices=("stage","build","callback","decode"))
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_IDCT","/tmp/vive-video-products/idct")))
    p.add_argument("--sources",type=Path);p.add_argument("--archive",type=Path);p.add_argument("--core",type=Path,default=ROOT/"core")
    p.add_argument("--native-c",type=Path);p.add_argument("--cc",default="clang");p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--cpu",type=int);p.add_argument("--rounds",type=int,default=2);p.add_argument("--seed",type=int,default=20261102)
    p.add_argument("--batches",type=int,default=64);p.add_argument("--repeats",type=int,default=1)
    p.add_argument("--sibling-idle-floor",type=float,default=.90);p.add_argument("--artifacts",type=Path)
    a=p.parse_args();a.cache=a.cache.resolve();a.sources=(a.sources or a.cache/"sources").resolve()
    if a.mode=="stage":stage(a.sources);return
    if a.mode=="build":
        if not a.archive:p.error("build requires --archive")
        a.archive=a.archive.resolve();a.native_c=(a.native_c or a.core/".lake/build/bin/nativeC").resolve();prepare(a);return
    if a.rounds<0 or min(a.batches,a.repeats)<1:p.error("rounds must be nonnegative and batches/repeats positive")
    meta=host(a.cpu,a.cc)
    if a.cpu is not None:os.sched_setaffinity(0,{a.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-idct-") as td:
        work=(a.artifacts or Path(td)).resolve();work.mkdir(parents=True,exist_ok=True)
        start=time.perf_counter_ns();d=run(a,work,meta);d["receiver_wall_ns"]=time.perf_counter_ns()-start
        data=json.dumps(d,indent=2)+"\n";(work/"report.json").write_text(data);print(data,end="")

if __name__=="__main__":main()
