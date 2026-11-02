#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay actual FFmpeg JPEG and H.264 decoder, command and installed-callback clocks."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import resource
import subprocess
import sys
import tempfile
import time
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from host import host, ticks, activity, idle_enough
ROOT = HERE.parents[3]
PORT = ROOT / "ports/ffmpeg"
sys.path[:0] = [str(PORT / "upstream"), str(PORT)]
from avclient import client_link
from qoi_upstream_check import link_line

JPEG = {
    "mjpeg-scan": ({"stock": "jpeg-stock", "tables": "jpeg-tables", "ordinary": "jpeg-ordinary"},
                   ("george-insect-rgb-baseline.jpg", "scenwin.mjpg", "mjpeg_field_order.avi", "m1.mxg")),
    "jls-scan": ({"stock": "jpeg-stock", "ordinary": "jpeg-ordinary", "lossless": "jpeg-full"},
                 ("4.jls", "128.jls", "ilv0_rst.jls", "ilv1_rst.jls")),
    "jls-sample": ({"charls": "charls", "external": "jpegls_sample-external", "local": "jpegls_sample-local"},
                   ("t8c2e0.jls", "t8c2e3.jls", "test8_ilv_sample_rm_7.jls", "test8_ilv_sample_rm_300.jls")),
}
for name in ("state", "golomb"):
    JPEG["jls-" + name] = ({"stock":"jls-stock", "external":f"jpegls_{name}-external",
                            "local":f"jpegls_{name}-local"},
                           ("ilv0_rst.jls", "ilv1_rst.jls", "t8c1e0.jls", "t16e0.jls"))
H264 = {
    "h264-luma": {"stock":"h264-stock", "scalar":"h264-luma-scalar",
                  "packed":"h264-luma-packed", "four-sample":"h264-luma-selected"},
    "h264-chroma": {"stock":"h264-stock", "scalar":"h264-chroma-scalar", "packed":"h264-chroma-selected"},
}
MC_FILMS = ("baseline.h264", "high10.h264", "phases-yuv420p.h264", "phases-yuv420p14le.h264",
            "complementary-yuv422p10le.h264")
CONFORMANCE = ("CVMANL2_TOSHIBA_B.264", "CAMANL2_TOSHIBA_B.264", "camp_mot_mbaff0_full.26l")


def jpeg_client(build, out, cc):
    cmd = client_link(build)
    cmd[0] = cc
    cmd[1:1] = ["-O3", "-UNDEBUG", "-I.", "-Isrc", str(PORT/"mjpeg/mjpeg_tables/bench.c")]
    cmd[cmd.index("ffprobe_g")] = str(out)
    subprocess.run(cmd, cwd=build, check=True)
    return out


def h264_client(build, out, cc):
    obj = out.with_suffix(".o")
    subprocess.run([cc, "-O3", "-std=c11", "-I", build, "-I", build/"src", "-c",
                    PORT/"h264_idct_bench.c", "-o", obj], check=True)
    cmd = [arg for arg in link_line(build) if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    i = cmd.index("ffmpeg_g")
    cmd[i:i+1] = [str(out), str(obj)]
    subprocess.run(cmd, cwd=build, check=True)


def qpel_client(build, out, cc, checked):
    cmd = [arg for arg in link_line(build) if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    obj = out.with_suffix(".o")
    source = PORT/"h264_mc_luma"
    subprocess.run([cc, "-std=c11", "-O3", "-I", build, "-I", build/"src", "-I", source,
                    f"-DCHECKED={int(checked)}", "-c", source/"fractional_bench.c", "-o", obj], check=True)
    i = cmd.index("ffmpeg_g")
    cmd[i:i+1] = [str(out), str(obj)]
    subprocess.run(cmd, cwd=build, check=True)
    return out


def process(argv, *, keep=False):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    child = subprocess.run(list(map(str, argv)), stdout=subprocess.PIPE if keep else subprocess.DEVNULL,
                           stderr=subprocess.PIPE, check=True)
    wall = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return child.stdout, {"process_wall_ns":wall, "process_cpu_ns":round(1e9 * (
        after.ru_utime-before.ru_utime+after.ru_stime-before.ru_stime))}


def command(build, film, sample, h264, max_frames=None):
    if build.is_file():
        return [build, film, "0"]
    argv = [build/"ffmpeg", "-nostdin", "-v", "error", "-threads", "1", "-flags", "+bitexact"]
    if not h264:
        argv += ["-idct", "simple"]
    argv += ["-i", film, "-map", "0:v:0", "-threads:v", "1", "-fps_mode", "passthrough"]
    if max_frames is not None:
        argv += ["-frames:v", str(max_frames)]
    if sample:
        argv += ["-pix_fmt", "rgb24"]
    return [*argv, "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]


def resolve(args, roles):
    overrides = dict(entry.split("=",1) for entry in args.arm)
    if set(overrides) - set(roles):
        raise ValueError(f"arm names for {args.profile} are {', '.join(roles)}")
    result = {}
    for name, label in roles.items():
        default = args.cache / label / ("client" if label == "charls" else "stock" if label.endswith("-stock") else "vive")
        path = Path(overrides.get(name, default)).resolve()
        if not (path if name=="charls" else path/"ffmpeg").is_file():
            raise FileNotFoundError(f"Build product {label} with video/build.py or pass --arm {name}=/path/to/build")
        result[name] = path
    return result


def order(names, index, seed):
    names = list(names)
    random.Random(seed).shuffle(names)
    rotation = index // 2 % len(names)
    rotated = names[rotation:] + names[:rotation]
    return list(reversed(rotated)) if index % 2 else rotated


def media_file(args, name):
    path = args.media / name
    if path.is_file():
        return path
    fixture = HERE / "fixtures" / name
    if fixture.is_file():
        return fixture
    raise FileNotFoundError(f"{name} is missing; use video/media.py or pass --media DIR or --file PATH")


def codecs(args, work):
    h264 = args.profile.startswith("h264-")
    conformance = args.profile == "h264-conformance"
    sample = args.profile == "jls-sample"
    if h264:
        roles = H264["h264-luma" if conformance else args.profile]
        names = CONFORMANCE if conformance else MC_FILMS
    else:
        roles, names = JPEG[args.profile]
    builds = resolve(args, roles)
    clients = {}
    if not conformance:
        for role, build in builds.items():
            if role == "charls":
                clients[role] = build
            else:
                exe = work/(role+"-resident")
                if h264:
                    h264_client(build, exe, args.cc)
                    clients[role] = exe
                else:
                    clients[role] = jpeg_client(build, exe, args.cc)
    films = [Path(p).resolve() for p in args.file] or [media_file(args,n) for n in names]
    cells = []
    for film in films:
        commands = {role:command(build,film,sample,h264,args.conformance_frames if conformance else None)
                    for role,build in builds.items()}
        expected = None
        for role, argv in commands.items():
            pixels, _ = process(argv,keep=True)
            if expected is None:
                if not pixels:
                    raise ValueError(f"empty frame output for {film}")
                expected = pixels
            elif pixels != expected:
                raise ValueError(f"complete decoded pixels differ for {role}/{film.name}")
        scopes = ("command",) if conformance else ("resident",) if h264 else ("resident","command")
        for scope in scopes:
            witnessed = None
            if scope == "resident":
                for role, exe in clients.items():
                    argv = [exe,"decode",film,str(args.repeats)] if h264 else [exe,film,str(args.repeats)]
                    output,_ = process(argv,keep=True)
                    values = list(map(int,output.split()))
                    witness = values[1:]
                    if not witness or (witnessed is not None and witness != witnessed):
                        raise ValueError(f"resident frame witness differs for {role}/{film.name}: {witness} vs {witnessed}")
                    witnessed = witness
                if sample and witnessed[-1] != len(expected) * args.repeats:
                    raise ValueError("independent CharLS and FFmpeg byte counts disagree")
            rows, groups = [], []
            block = 0
            while block < args.rounds:
                start_ticks = ticks(args.siblings)
                group = []
                for rank,role in enumerate(order(list(builds),block,args.seed)):
                    if scope=="command":
                        _, timing = process(commands[role])
                    else:
                        argv = [clients[role],"decode",film,str(args.repeats)] if h264 else [clients[role],film,str(args.repeats)]
                        raw,timing = process(argv,keep=True)
                        values = list(map(int,raw.split()))
                        if values[1:] != witnessed:
                            raise ValueError(f"frame witness changed during {role}/{film.name}")
                        timing["resident_wall_ns" if h264 else "resident_cpu_ns"] = values[0]
                    group.append({"round":block,"rank":rank,"arm":role,**timing})
                busy = activity(start_ticks,ticks(args.siblings))
                accepted = idle_enough(busy,args.sibling_idle_floor)
                groups.append({"round":block,"attempt":len(groups),"accepted":accepted,"siblings":busy,
                               "arm_order":[r["arm"] for r in group],"rejected_samples":[] if accepted else group})
                if accepted:
                    rows.extend(group); block += 1
                if len(groups) > args.rounds*5+8:
                    raise RuntimeError(f"sibling remained busy during {film.name}/{scope}")
            cells.append({"file":film.name,"scope":scope,"decoded_bytes":len(expected),
                          "decoded_crc32":f"{zlib.crc32(expected):08x}","resident_witness":witnessed,"samples":rows,"groups":groups})
    return {"products":{k:str(v) for k,v in builds.items()},"cases":cells,
            "boundary":"The resident JPEG clients open, decode, drain and close a codec on preloaded original packets. "
                       "CharLS constructs a decoder on a resident source. The H.264 client clocks preloaded-packet decoding "
                       "through final frame drain. Command samples cover demux, decode, raw output to /dev/null and process exit."}


def callbacks(args, work):
    builds = resolve(args,H264["h264-luma"])
    executables = {name:qpel_client(build,work/(name+"-qpel"),args.cc,name!="stock") for name,build in builds.items()}
    results = []
    for depth in (8,10,14):
        witness = None
        for role,exe in executables.items():
            output = work/(role+"-rows.bin")
            # Eight calls visit each of the four origins with both put and average.
            stdout,_ = process([exe,args.callback_calls if args.rounds else 8,depth,output],keep=True)
            pixels = output.read_bytes()
            if len(stdout.splitlines())!=96 or not pixels or (witness is not None and pixels!=witness):
                raise ValueError(f"installed qpel callback pixels differ for depth {depth}/{role}")
            witness = pixels
        observations, groups = [], []
        block = 0
        while block < args.rounds:
            start_ticks = ticks(args.siblings)
            group = []
            for rank,role in enumerate(order(list(builds),block,args.seed)):
                output = work/(role+"-rows.bin")
                raw, clocks = process([executables[role],args.callback_calls,depth,output],keep=True)
                if output.read_bytes()!=witness or len(raw.splitlines())!=96:
                    raise ValueError(f"timed qpel output differs for {role}/{depth}")
                group.append({"round":block,"rank":rank,"arm":role,**clocks,"rows":[]})
                for line in raw.splitlines():
                    d,side,phase,sign,calls,ns = map(int,line.split())
                    group[-1]["rows"].append({"round":block,"rank":rank,"arm":role,"depth":d,"width":side,"phase":phase,
                                         "stride_sign":sign,"calls":calls,"callback_ns":ns})
            busy=activity(start_ticks,ticks(args.siblings))
            accepted=idle_enough(busy,args.sibling_idle_floor)
            groups.append({"round":block,"attempt":len(groups),"accepted":accepted,"siblings":busy,
                           "arms":[{k:v for k,v in arm.items() if k!="rows"} for arm in group],
                           "rejected_rows":[] if accepted else [r for arm in group for r in arm["rows"]]})
            if accepted:
                for arm in group:
                    observations.extend(arm["rows"])
                block+=1
            if len(groups)>args.rounds*5+8:
                raise RuntimeError(f"sibling remained busy during {depth}-bit installed qpel")
        results.append({"depth":depth,"verified_callback_rows":96,"checked_bytes":len(witness),"samples":observations,"groups":groups})
    return {"products":{k:str(v) for k,v in builds.items()},"cases":results,
            "boundary":"The original client alternates installed put and average callbacks over four destinations for "
                       "all 16 phases, both stride signs and widths 4, 8 and 16. The native timer includes predictor and "
                       "destination transfer. Output reads, complete-byte comparisons and process launch are excluded."}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile",choices=(*JPEG,*H264,"h264-conformance","h264-callback"))
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_PRODUCTS","/tmp/vive-video-products/cache")))
    p.add_argument("--media",type=Path,default=Path(os.environ.get("VIVE_VIDEO_MEDIA","/tmp/vive-video-products/media")))
    p.add_argument("--arm",action="append",default=[],metavar="NAME=BUILD")
    p.add_argument("--file",action="append",default=[],metavar="PATH")
    p.add_argument("--rounds",type=int,default=2,help="zero validates complete outputs and resident witnesses")
    p.add_argument("--repeats",type=int,default=1)
    p.add_argument("--callback-calls",type=int,default=64)
    p.add_argument("--conformance-frames",type=int,default=6)
    p.add_argument("--seed",type=int,default=20261102)
    p.add_argument("--sibling-idle-floor",type=float,default=0.90)
    p.add_argument("--cpu",type=int)
    p.add_argument("--cc",default="clang")
    p.add_argument("--artifacts",type=Path)
    a=p.parse_args()
    if a.rounds<0 or min(a.repeats,a.conformance_frames,a.callback_calls)<1:
        p.error("rounds must be nonnegative and other counts positive")
    metadata=host(a.cpu,a.cc)
    a.siblings=metadata.get("siblings",[])
    if a.cpu is not None:
        os.sched_setaffinity(0,{a.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-video-product-") as temp:
        work=(a.artifacts or Path(temp)).resolve()
        work.mkdir(exist_ok=True,parents=True)
        started=time.perf_counter_ns()
        report=(callbacks if a.profile=="h264-callback" else codecs)(a,work)
        report.update({"profile":a.profile,"host":metadata,"seed":a.seed,"rounds":a.rounds,
                       "resident_repeats":a.repeats,"callback_calls":a.callback_calls,"conformance_frames":a.conformance_frames,
                       "sibling_idle_floor":a.sibling_idle_floor,"receiver_wall_ns":time.perf_counter_ns()-started})
        if a.profile=="h264-callback":
            report["warm_callback_ns"]=sum(r["callback_ns"] for c in report["cases"] for r in c["samples"])
            report["timed_process_wall_ns"]=sum(arm["process_wall_ns"] for c in report["cases"]
                for g in c["groups"] if g["accepted"] for arm in g["arms"])
        else:
            report["warm_resident_ns"]=sum(r.get("resident_cpu_ns",r.get("resident_wall_ns",0))
                for c in report["cases"] for r in c["samples"])
            report["timed_process_wall_ns"]=sum(r["process_wall_ns"] for c in report["cases"] for r in c["samples"])
        text=json.dumps(report,indent=2)+"\n"
        (work/"report.json").write_text(text)
        print(text,end="")


if __name__=="__main__":
    main()
