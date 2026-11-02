#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay FFmpeg's NAL extraction and bit-length calculation on the same resident workspace."""
import argparse
import ctypes
import io
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tarfile
import tempfile
import time

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3];sys.path.insert(0,str(HERE))
from host import host,ticks,activity,idle_enough

SCALAR="56999925f08831f07655bcd2d8e1b23dc22f0f37"
PACKED="7ce1aae13"
ISSUER="32b6a250d8c5996a3837d730d3839003458331c3"


def stage(dest):
    names=["ports/ffmpeg/"+n for n in ("h264_nal.vive","h264_nal_check.py","h264_nal_compare.py",
        "upstream/build.py","upstream/h264_nal_build.py","upstream/h264_nal.patch","upstream/h264_nal.h",
        "upstream/h264_nal_adapter.h","upstream/h264_nal_probe.c","upstream/qoi_upstream_check.py","upstream/qoi_build.py","reference.py")]
    dest.mkdir(parents=True,exist_ok=True)
    raw=subprocess.check_output(["git","-C",ROOT,"archive",PACKED,*names,"core/runtime","core/std/byte_io.vive"])
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:archive.extractall(dest,filter="data")
    for name in ("ports/ffmpeg/h264_nal.vive","core/std/byte_io.vive"):
        path=dest/"scalar"/name;path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(subprocess.check_output(["git","-C",ROOT,"show",SCALAR+":"+name]))


def modules(a):
    port=a.sources/"ports/ffmpeg";sys.path[:0]=[str(port/"upstream"),str(port)]
    import h264_nal_build,h264_nal_check
    return h264_nal_build,h264_nal_check


def build(a):
    if not (a.sources/"scalar/ports/ffmpeg/h264_nal.vive").is_file():stage(a.sources)
    builder,_=modules(a)
    for mode in ("stock","vive"):
        if not (a.cache/mode/"ffmpeg").is_file():
            builder.build(a.cache,a.archive,mode,a.native_c,a.cc,a.jobs)
    for arm,source in (("scalar",a.sources/"scalar/ports/ffmpeg/h264_nal.vive"),("packed",a.sources/"ports/ffmpeg/h264_nal.vive")):
        link=a.cache/(arm+"-link");builder.library(link,a.native_c,a.cc,source)


def run(a,work,metadata):
    _,check=modules(a)
    probes={"stock":check.Probe(work,a.cache/"stock","stock")}
    comparisons={}
    for arm in ("scalar","packed"):
        probes[arm]=check.Probe(work,a.cache/"vive",arm,a.cache/(arm+"-link")/"libvive_nal.a")
        check.check_host_views(probes[arm])
        comparisons[arm]=check.directed_and_fuzz(probes["stock"],probes[arm])
    if not all(p.lib.probe_denied_positions() for p in probes.values()):
        raise ValueError("FFmpeg skipped-position allocation refusal differs")
    arms=list(probes);random.Random(a.seed).shuffle(arms);cells=[]
    for name,data in check.timing_cases():
        source=ctypes.create_string_buffer(data,len(data)+64)
        for small in (0,1):
            reps=max(4,a.bytes_per_batch//len(data))
            totals=[p.lib.measure(source,len(data),small,reps) for p in probes.values()]
            if len(set(totals))!=1:raise ValueError("warmed NAL extraction witnesses differ")
            cell={"case":name,"bytes":len(data),"small_padding":small,"repetitions":reps,"result_sum":totals[0],
                  "samples":[],"groups":[]};block=0
            while block<a.rounds:
                rot=block//2%3;order=arms[rot:]+arms[:rot]
                if block%2:order=order[::-1]
                before=ticks(metadata.get("siblings",[]));samples=[]
                for rank,arm in enumerate(order):
                    start=time.perf_counter_ns();total=probes[arm].lib.measure(source,len(data),small,reps)
                    elapsed=time.perf_counter_ns()-start
                    if total!=totals[0]:raise ValueError("timed NAL extraction witness differs")
                    samples.append({"round":block,"rank":rank,"arm":arm,"elapsed_ns":elapsed,"items":reps})
                busy=activity(before,ticks(metadata.get("siblings",[])));accepted=idle_enough(busy,a.sibling_idle_floor)
                cell["groups"].append({"round":block,"order":order,"siblings":busy,"accepted":accepted,
                                       "rejected_samples":[] if accepted else samples})
                if accepted:cell["samples"].extend(samples);block+=1
                if len(cell["groups"])>a.rounds*5+8:raise RuntimeError("sibling remained busy during resident NAL extraction")
            cells.append(cell)
    return {"profile":"h264-nal-workspace","host":metadata,"seed":a.seed,"rounds":a.rounds,"cases":cells,
            "differential_cases_against_stock":comparisons,"denied_positions_arms":list(probes),
            "source_revisions":{"scalar":SCALAR,"packed":PACKED,"issuer":ISSUER},
            "warm_operation_ns":sum(s["elapsed_ns"] for c in cells for s in c["samples"]),
            "boundary":"The original C probe repeatedly calls FFmpeg extraction and bit-length computation on each padded packet using its reusable AVCodec workspace. The monotonic clock wraps this batch call. Video decoding, input construction and differential checks precede timing."}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("mode",choices=("stage","build","run"))
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_NAL","/tmp/vive-video-products/nal")))
    p.add_argument("--sources",type=Path);p.add_argument("--native-c",type=Path);p.add_argument("--archive",type=Path)
    p.add_argument("--cc",default="clang");p.add_argument("--jobs",type=int,default=4);p.add_argument("--cpu",type=int)
    p.add_argument("--rounds",type=int,default=2);p.add_argument("--seed",type=int,default=8911);p.add_argument("--bytes-per-batch",type=int,default=500000)
    p.add_argument("--sibling-idle-floor",type=float,default=.90);p.add_argument("--artifacts",type=Path)
    a=p.parse_args();a.cache=a.cache.resolve();a.sources=(a.sources or a.cache/"sources").resolve()
    if a.mode=="stage":stage(a.sources);return
    os.environ["CC"]=a.cc
    if a.mode=="build":
        if not a.archive or not a.native_c:p.error("build requires the original source archive and compiler")
        a.archive=a.archive.resolve();a.native_c=a.native_c.resolve();build(a);return
    if a.rounds<0 or a.bytes_per_batch<1:p.error("rounds must be nonnegative and bytes per batch positive")
    metadata=host(a.cpu,a.cc)
    if a.cpu is not None:os.sched_setaffinity(0,{a.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-nal-") as td:
        work=(a.artifacts or Path(td)).resolve();work.mkdir(parents=True,exist_ok=True)
        start=time.perf_counter_ns();record=run(a,work,metadata);record["receiver_wall_ns"]=time.perf_counter_ns()-start
        text=json.dumps(record,indent=2)+"\n";(work/"report.json").write_text(text);print(text,end="")

if __name__=="__main__":main()
