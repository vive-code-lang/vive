#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Clock the original registered PNG AVCodec on its eight resident PNG packets."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
import zlib

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3];PORT=ROOT/"ports/ffmpeg"
sys.path[:0]=[str(HERE),str(PORT/"upstream"),str(PORT)]
from host import host,ticks,activity,idle_enough
from png_build import build as ffmpeg_build,library
from png_timing import corpus,harness
from png_check import SIGNATURE,chunk
from qoi_upstream_check import link_line

ORIGINAL="9126ce2526687322dfa884fd8fd7c835d8ee3904"
PACKED="d3407a784"


def stage(directory):
    directory.mkdir(parents=True,exist_ok=True)
    for name,revision in (("original",ORIGINAL),("packed",PACKED)):
        data=subprocess.check_output(["git","-C",ROOT,"show",revision+":ports/ffmpeg/png.vive"])
        (directory/(name+".vive")).write_bytes(data)


def build(a):
    a.cache.mkdir(parents=True,exist_ok=True)
    if not (a.sources/"packed.vive").is_file():stage(a.sources)
    sources={}
    for arm in ("original","packed"):
        text=(a.sources/(arm+".vive")).read_text()
        if "import storage" not in (a.core/"std/byte_io.vive").read_text().splitlines():
            text=text.removeprefix("import storage\n")
        sources[arm]=a.cache/(arm+".vive");sources[arm].write_text(text)
    if not (a.stock/"ffmpeg").is_file():
        ffmpeg_build(a.stock.parent,a.archive,"stock",a.native_c,a.cc,a.jobs)
    checked=a.cache/"vive"
    if not (checked/"ffmpeg").is_file():
        ffmpeg_build(a.cache,a.archive,"vive",a.native_c,a.cc,a.jobs,source=sources["packed"])
    driver=a.cache/"clients";driver.mkdir(exist_ok=True)
    harness(a.stock,driver,"stock");harness(checked,driver,"packed")
    baseline=a.cache/"original-link";library(baseline,a.native_c,a.cc,source=sources["original"])
    cmd=[arg for arg in link_line(checked) if not(arg.startswith("fftools/") and arg.endswith(".o"))]
    cmd[cmd.index("-lvive_png")]=str(baseline/"libvive_png.a")
    index=cmd.index("ffmpeg_g");cmd[index:index+1]=[str(driver/"original"),str(driver/"packed.o")]
    subprocess.run(cmd,cwd=checked,check=True)


def run(a,work,metadata):
    cases=corpus(a.stock,work);arms=["stock","original","packed"];random.Random(a.seed).shuffle(arms)
    invalid=work/"bad-zlib.png"
    output=[];bad_checks=0
    for (content,w,h,layout),(rgba,packet,historical_frames,kinds) in cases.items():
        frames=a.small_frames if w==128 else a.large_frames
        data=packet.read_bytes();raw=rgba.read_bytes()
        if not bad_checks:
            invalid.write_bytes(data[:33]+chunk(b"IDAT",b"invalid zlib stream")+chunk(b"IEND",b""))
            for arm in arms:
                status=subprocess.run([a.cache/"clients"/arm,str(w),str(h),rgba,invalid,"1"],
                                      capture_output=True).returncode
                if status==0:raise ValueError(f"registered PNG accepted malformed IDAT for {arm}")
                bad_checks+=1
        def decode(arm,repeats):
            return int(subprocess.check_output([a.cache/"clients"/arm,str(w),str(h),rgba,packet,str(repeats)],text=True))
        for arm in arms:decode(arm,1)
        cell={"content":content,"width":w,"height":h,"layout":layout,"frames":frames,"historical_frames":historical_frames,
              "packet_bytes":len(data),"checked_rgba_bytes_per_arm":len(raw),"rgba_crc32":f"{zlib.crc32(raw):08x}",
              "filter_rows":dict(Counter(kinds)),"samples":[],"groups":[]}
        block=0
        while block<a.rounds:
            rot=block//2%len(arms);order=arms[rot:]+arms[:rot]
            if block%2:order=order[::-1]
            before=ticks(metadata.get("siblings",[]));samples=[]
            for rank,arm in enumerate(order):
                start=time.perf_counter_ns();elapsed=decode(arm,frames)
                samples.append({"round":block,"rank":rank,"arm":arm,"frames":frames,
                                "decoder_ns":elapsed,"process_wall_ns":time.perf_counter_ns()-start})
            busy=activity(before,ticks(metadata.get("siblings",[])));accepted=idle_enough(busy,a.sibling_idle_floor)
            cell["groups"].append({"round":block,"accepted":accepted,"siblings":busy,"order":order,
                                   "rejected_samples":[] if accepted else samples})
            if accepted:cell["samples"].extend(samples);block+=1
            if len(cell["groups"])>a.rounds*5+8:raise RuntimeError("sibling remained busy during registered PNG")
        output.append(cell)
    return {"profile":"png-registered","source_original":ORIGINAL,"source_packed":PACKED,"host":metadata,
            "seed":a.seed,"rounds":a.rounds,"malformed_idat_refusals":bad_checks,"cases":output,
            "warm_decoder_ns":sum(s["decoder_ns"] for c in output for s in c["samples"]),
            "timed_process_wall_ns":sum(s["process_wall_ns"] for c in output for s in c["samples"]),
            "boundary":"The original public AVCodec client compares every RGBA pixel and warms three frames before timing avcodec_send_packet, avcodec_receive_frame and av_frame_unref. File reads, packet allocation, context creation and comparison precede the clock."}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("stage","build","run"))
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_PNG_CODEC","/tmp/vive-video-products/png-codec")))
    p.add_argument("--stock",type=Path,help="pinned PNG stock FFmpeg build directory")
    p.add_argument("--sources",type=Path);p.add_argument("--archive",type=Path);p.add_argument("--core",type=Path,default=ROOT/"core")
    p.add_argument("--native-c",type=Path);p.add_argument("--cc",default="clang");p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--cpu",type=int);p.add_argument("--rounds",type=int,default=2);p.add_argument("--seed",type=int,default=8911)
    p.add_argument("--small-frames",type=int,default=8);p.add_argument("--large-frames",type=int,default=4)
    p.add_argument("--sibling-idle-floor",type=float,default=.90);p.add_argument("--artifacts",type=Path)
    a=p.parse_args();a.cache=a.cache.resolve();a.sources=(a.sources or a.cache/"sources").resolve()
    a.stock=(a.stock or a.cache/"stock").resolve()
    if a.mode=="stage":stage(a.sources);return
    if a.mode=="build":
        if not a.archive:p.error("build requires --archive")
        a.native_c=(a.native_c or a.core/".lake/build/bin/nativeC").resolve();a.archive=a.archive.resolve();build(a);return
    if a.rounds<0 or min(a.small_frames,a.large_frames)<1:p.error("rounds must be nonnegative and frame counts positive")
    metadata=host(a.cpu,a.cc)
    if a.cpu is not None:os.sched_setaffinity(0,{a.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-png-codec-") as td:
        work=(a.artifacts or Path(td)).resolve();work.mkdir(parents=True,exist_ok=True)
        start=time.perf_counter_ns();record=run(a,work,metadata);record["receiver_wall_ns"]=time.perf_counter_ns()-start
        result=json.dumps(record,indent=2)+"\n";(work/"report.json").write_text(result);print(result,end="")

if __name__=="__main__":main()
