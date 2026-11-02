#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Clock the historical ExtractPlanes and AlphaExtract graphs and separate wait4 CPU components."""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
import zlib

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from host import activity,host,idle_enough,ticks

ARMS=("native","base","selected","compact")


def pattern(length,offset):
    period=bytes((i+offset)&255 for i in range(256))
    return (period*((length+255)//256))[:length]


def fixtures(width,height,fmt,filter_name):
    planar=fmt=="yuva420p10be"
    channels=4 if fmt=="rgba" or planar else 3
    unit=2 if fmt in ("rgb48be","yuva420p10be") else 1
    plane_pixels=[width*height,(width//2)*(height//2),(width//2)*(height//2),width*height] if planar else [width*height]*channels
    length=sum(plane_pixels)*unit
    frames=[pattern(length,offset) for offset in (3,23,48,127)]
    choice=[3] if filter_name=="alphaextract" else range(channels)
    outputs=[]
    for frame in frames:
        image=[]
        for channel in choice:
            if planar:
                start=sum(plane_pixels[:channel])*unit
                plane=frame[start:start+plane_pixels[channel]*unit]
            else:
                plane=bytearray(plane_pixels[channel]*unit)
                for byte in range(unit):
                    plane[byte::unit]=frame[channel*unit+byte::channels*unit]
                plane=bytes(plane)
            image.append(plane)
        outputs.append(image)
    return b"".join(frames),outputs


def checksum(images,count):
    total=0
    for i in range(count):
        for plane in images[i%4]:
            total=(65599*total+plane[0]+256*plane[-1])&((1<<64)-1)
    return total


def child(argv,capture=False):
    with tempfile.TemporaryFile() as err:
        start=time.perf_counter_ns()
        proc=subprocess.Popen(argv,stdout=subprocess.PIPE if capture else subprocess.DEVNULL,stderr=err)
        output=proc.stdout.read() if capture else b""
        _,status,rusage=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(status)
        elapsed=time.perf_counter_ns()-start
        if proc.returncode:
            err.seek(0)
            raise RuntimeError(f"{argv[0]} exited {proc.returncode}: {err.read().decode(errors='replace')}")
    user=round(rusage.ru_utime*1e9);system=round(rusage.ru_stime*1e9)
    return output,{"process_wall_ns":elapsed,"wait4_user_ns":user,"wait4_system_ns":system,
                   "wait4_cpu_ns":user+system,"minor_faults":rusage.ru_minflt,"major_faults":rusage.ru_majflt,
                   "voluntary":rusage.ru_nvcsw,"involuntary":rusage.ru_nivcsw}


def whole_args(original,exe,input_file,frames,output):
    argv=[str(exe),*original[1:]]
    stream=0
    for i,arg in enumerate(argv):
        if i and argv[i-1]=="-frames:v":argv[i]=str(frames)
        elif arg.startswith("$RUN/work/frames/"):argv[i]=str(input_file)
        elif arg=="/dev/null" and output is not None:
            argv[i]=str(output/f"plane{stream}.raw");stream+=1
    return argv


def observe(a,work,metadata):
    cohort=json.loads((a.sources/"cohort.json").read_text())
    products=json.loads((a.cache/"products.json").read_text())
    arms=list(ARMS);random.Random(a.seed).shuffle(arms)
    # Each exact historical input is shared by its resident and CLI observations.
    rows=[];verified=0
    for i in range(0,len(cohort["cells"]),2):
        resident,whole=cohort["cells"][i:i+2]
        _,w,h,fmt,mode,_=resident["argv"]["native"];width,height=int(w),int(h)
        raw,images=fixtures(width,height,fmt,mode)
        input_file=work/f"{fmt}-{width}.raw";input_file.write_bytes(raw)
        expected=[b"".join(image[n] for image in images) for n in range(len(images[0]))]
        oracle_bytes=sum(map(len,expected))
        if oracle_bytes!=resident["four_frame_oracle_bytes"]:
            raise ValueError("original graph output extent differs from independent plane sampler")
        verified+=oracle_bytes
        opts="-" if mode=="alphaextract" else "y+u+v+a" if fmt=="yuva420p10be" else "r+g+b+a" if fmt=="rgba" else "r+g+b"
        # Both shipping-shaped scalar controls qualify complete CLI bytes separately from the timed alternate-map arms.
        for arm in (*ARMS,"shipping-base","shipping-final"):
            folder=work/"pixels";folder.mkdir(exist_ok=True)
            if arm in ARMS:
                warm,_=child([a.cache/arm/"qualify-resident",w,h,fmt,mode,opts,input_file,"0",folder],True)
                n,planes,graph_warm,_,_,_=map(int,warm.split())
                if n or planes!=len(expected) or graph_warm!=checksum(images,4):
                    raise ValueError(f"resident graph witness differs for {arm}/{fmt}/{mode}")
                if any((folder/f"plane{k}.raw").read_bytes()!=v for k,v in enumerate(expected)):
                    raise ValueError(f"resident plane pixels differ for {arm}/{fmt}/{mode}")
            original,_=child([a.cache/arm/"resident",w,h,fmt,mode,"1"],True)
            _,_,checked,n=map(int,original.split())
            if n!=1 or checked!=oracle_bytes:
                raise ValueError(f"original resident failed its four-frame plane oracle for {arm}/{fmt}/{mode}")
            child(whole_args(whole["argv"]["native"],a.cache/arm/"ffmpeg",input_file,4,folder))
            if any((folder/f"plane{k}.raw").read_bytes()!=v for k,v in enumerate(expected)):
                raise ValueError(f"whole-command plane pixels differ for {arm}/{fmt}/{mode}")
        count=a.sd_frames if width==352 else a.hd_frames
        for scope in ("resident","cli"):
            cell={"width":width,"height":height,"format":fmt,"filter":mode,"scope":scope,"frames":count,
                  "historical_timed_frames":resident["timed_frames"],"verified_bytes_per_arm":oracle_bytes,
                  "plane_crc32":[f"{zlib.crc32(v):08x}" for v in expected],"samples":[],"groups":[]}
            block=0
            while block<a.rounds:
                rotation=(block//2)%len(arms);order=arms[rotation:]+arms[:rotation]
                if block%2:order=order[::-1]
                before=ticks(metadata.get("siblings",[]));samples=[]
                for rank,arm in enumerate(order):
                    if scope=="resident":
                        out,clocks=child([a.cache/arm/"resident",w,h,fmt,mode,str(count)],True)
                        cpu,wall,checked,n=map(int,out.split())
                        if n!=count or checked!=oracle_bytes:
                            raise ValueError(f"original timed resident returned incomplete planes for {arm}/{fmt}/{mode}")
                        clocks.update(graph_wall_ns=wall,graph_cpu_ns=cpu,workload_cpu_ns=cpu,verified_bytes=checked)
                    else:
                        _,clocks=child(whole_args(whole["argv"]["native"],a.cache/arm/"ffmpeg",input_file,count,None))
                        clocks["workload_cpu_ns"]=clocks["wait4_cpu_ns"]
                    samples.append({"round":block,"rank":rank,"arm":arm,**clocks})
                busy=activity(before,ticks(metadata.get("siblings",[])));accepted=idle_enough(busy,a.sibling_idle_floor)
                cell["groups"].append({"round":block,"order":order,"siblings":busy,"accepted":accepted,
                                       "rejected_samples":[] if accepted else samples})
                if accepted:cell["samples"].extend(samples);block+=1
                if len(cell["groups"])>a.rounds*5+8:raise RuntimeError("sibling remained busy during ExtractPlanes")
            rows.append(cell)
        input_file.unlink()
    return {"profile":"extractplanes","seed":a.seed,"rounds":a.rounds,"host":metadata,"cases":rows,
            "four_frame_oracle_bytes_per_arm":verified,"products":products,
            "warm_graph_cpu_ns":sum(s["graph_cpu_ns"] for c in rows if c["scope"]=="resident" for s in c["samples"]),
            "timed_process_wall_ns":sum(s["process_wall_ns"] for c in rows for s in c["samples"]),
            "boundary":"The resident timer surrounds the registered single-thread libavfilter graph on preloaded frames after four warm frames. Whole FFmpeg reads the same four-frame raw file in a loop and writes each selected plane to the null device. Every child has separate wait4 user and system CPU."}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_PACKED","/tmp/vive-video-products/packed")))
    p.add_argument("--sources",type=Path)
    p.add_argument("--cpu",type=int)
    p.add_argument("--cc",default="clang")
    p.add_argument("--rounds",type=int,default=2)
    p.add_argument("--seed",type=int,default=20261102)
    p.add_argument("--sd-frames",type=int,default=8)
    p.add_argument("--hd-frames",type=int,default=4)
    p.add_argument("--sibling-idle-floor",type=float,default=.90)
    p.add_argument("--artifacts",type=Path)
    a=p.parse_args();a.cache=a.cache.resolve();a.sources=(a.sources or a.cache/"sources").resolve()
    if a.rounds<0 or min(a.sd_frames,a.hd_frames)<1:p.error("rounds must be nonnegative and frame counts positive")
    metadata=host(a.cpu,a.cc)
    if a.cpu is not None:os.sched_setaffinity(0,{a.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-packed-graph-") as td:
        work=(a.artifacts or Path(td)).resolve();work.mkdir(parents=True,exist_ok=True)
        start=time.perf_counter_ns();record=observe(a,work,metadata);record["receiver_wall_ns"]=time.perf_counter_ns()-start
        result=json.dumps(record,indent=2)+"\n";(work/"report.json").write_text(result);print(result,end="")

if __name__=="__main__":main()
