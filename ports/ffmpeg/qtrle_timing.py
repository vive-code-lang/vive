"""Qualify or time temporally coherent FFmpeg QTRLE send/receive traces."""
import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import statistics
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from qtrle_check import OUT, UP, PIN, cmd, movie_frames

PROFILES=("literal-key","repeat-key","delta","duplicate","mixed")
SIZES=((160,90),(640,360))


def driver(build,work,mode):
    path=work/("timer-"+mode)
    conf=dict(line.split("=",1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
              if "=" in line and not line.startswith("#"))
    args=[os.environ.get("CC","cc"),"-std=c11","-O3","-I",build,"-I",build/"src",UP/"qtrle_timing.c",
          build/"libavcodec/libavcodec.a",build/"libavutil/libavutil.a"]
    if mode=="vive":
        args.append("-L"+str(build.parent/"link"))
    for lib in ("avcodec","avutil"):
        args+=shlex.split(conf["EXTRALIBS-"+lib])
    subprocess.run([*args,"-o",path],check=True)
    return path


def images(profile,w,h):
    template=bytes((x*41+y*17+c*83)&255 for y in range(h) for x in range(w) for c in range(3))
    if profile=="literal-key":
        return [bytes((v+11*k)&255 for v in template) for k in range(4)],0,1
    if profile=="repeat-key":
        def bands(k):
            return b"".join(bytes(((k+11*y)&255,47,83))*(w//2)+
                            bytes((15,(k+23*y)&255,133))*(w-w//2) for y in range(h))
        return [bands(k) for k in range(4)],0,1
    if profile=="duplicate":
        return [template]*5,1,60
    if profile=="delta":
        def edit(k):
            frame=bytearray(template)
            for y in range(h//3,h//3+3):
                at=3*(y*w+w//3)
                frame[at:at+24]=bytes((k,19,211))*8
            return bytes(frame)
        # Each six-delta cycle restores the initial state before the next one.
        return [template,edit(55),edit(128),template,edit(55),edit(128),template],1,60
    return movie_frames(w,h),0,5


def pixel_mix(packet,width,height):
    """Count encoded work in accepted stock packets, including preserved rows."""
    literal=repeat=0
    if len(packet)>=8:
        partial=bool(int.from_bytes(packet[4:6],"big")&8)
        pos=14 if partial else 6
        lines=int.from_bytes(packet[10:12],"big") if partial else height
        for _ in range(lines):
            skip=packet[pos];pos+=1
            if not skip: break
            while True:
                code=packet[pos];pos+=1
                if code==255: break
                if code==0: pos+=1
                elif code<128: literal+=code;pos+=code*3
                else: repeat+=256-code;pos+=3
    return literal,repeat,width*height-literal-repeat


def trace(root,work,profile,w,h):
    frames,first,gop=images(profile,w,h)
    movie=work/f"{profile}-{w}.mov"
    ffmpeg=root/"stock/ffmpeg"
    cmd(ffmpeg,"-y","-v","error","-f","rawvideo","-pix_fmt","rgb24","-s",f"{w}x{h}","-r","11",
        "-i","pipe:0","-c:v","qtrle","-threads","1","-pix_fmt","rgb24","-g",str(gop),movie,
        data=b"".join(frames))
    entries=json.loads(cmd(root/"stock/ffprobe","-v","error","-select_streams","v:0","-show_entries",
                           "packet=pos,size,flags","-of","json",movie))["packets"]
    assert len(entries)==len(frames)
    contents=movie.read_bytes()
    packets=[]
    kinds=[]
    for entry in entries:
        start,length=int(entry["pos"]),int(entry["size"])
        packet=contents[start:start+length]
        packets.append(packet)
        kinds.append("duplicate" if length<8 else "key" if "K" in entry["flags"] else "delta")
    path=work/f"{profile}-{w}.trace"
    with path.open("wb") as out:
        out.write(struct.pack("<4I",w,h,len(frames),first))
        for packet in packets:
            out.write(struct.pack("<I",len(packet)));out.write(packet)
    # Both policy paths decode two cycles, writing every RGB byte outside timing.
    expected=b"".join(frames[first:])*2
    sums=[]
    for mode in ("stock","vive"):
        for hold in (0,1):
            pixels=work/"qualify.rgb"
            info=cmd(work/("timer-"+mode),path,str(hold),"2","qualify",pixels)
            elapsed,count,value=map(int,info.split())
            assert elapsed==0 and count==2*(len(frames)-first) and pixels.read_bytes()==expected,(profile,w,mode,hold)
            sums.append(value)
    assert len(set(sums))==1
    counts=[sum(group) for group in zip(*(pixel_mix(p,w,h) for p in packets[first:]))]
    return {"profile":profile,"width":w,"height":h,"packet_kinds":kinds,"first_timed":first,
            "packets_per_cycle":len(frames)-first,"bytes_per_packet":[len(p) for p in packets],
            "pixels_per_cycle":dict(zip(("literal","repeated","preserved"),counts)),
            "qualification_rgb_bytes_per_variant_and_policy":len(expected),"qualification_sum":sums[0]}


def prepare(root,work):
    work.mkdir(exist_ok=True)
    for mode in ("stock","vive"):
        driver(root/mode,work,mode)
    rows=[trace(root,work,profile,w,h) for w,h in SIZES for profile in PROFILES]
    info={"upstream_revision":PIN,"fixtures":"Pinned stock QTRLE encoder; whole RGB output checked across two consecutive cycles in both variants and retained/released policies.","traces":rows}
    (work/"qualified.json").write_text(json.dumps(info,indent=2)+"\n")
    return info


def time_traces(root,work,rounds,cpu):
    info=json.loads((work/"qualified.json").read_text())
    rows=[]
    for case in info["traces"]:
        profile,w,h=case["profile"],case["width"],case["height"]
        path=work/f"{profile}-{w}.trace"
        count=case["packets_per_cycle"]
        target=1024 if profile=="duplicate" else 256 if profile=="delta" else max(12,8388608//(3*w*h))
        loops=max(1,(target+count-1)//count)
        for hold in (0,1):
            pairs=[];expected=None
            for i in range(rounds):
                order=["stock","vive"] if i%2==0 else ["vive","stock"]
                row={"order":order,"elapsed_ns":{}}
                for name in order:
                    output=cmd(work/("timer-"+name),path,str(hold),str(loops),"time","-")
                    elapsed,n,value=map(int,output.split())
                    if expected is None: expected=value
                    assert n==count*loops and expected==value
                    row["elapsed_ns"][name]=elapsed
                    row[name]=elapsed/n
                pairs.append(row)
            rows.append({**case,"hold_previous":bool(hold),"frames_per_observation":count*loops,
                         "result_sum":expected,"stock_ns":statistics.median(x["stock"] for x in pairs),
                         "vive_ns":statistics.median(x["vive"] for x in pairs),
                         "paired_ratio":statistics.median(x["vive"]/x["stock"] for x in pairs),
                         "paired_ns_per_frame":pairs})
    totals={name:sum(p["elapsed_ns"][name] for r in rows for p in r["paired_ns_per_frame"])
            for name in ("stock","vive")}
    return {"upstream_revision":PIN,"cpu":cpu,"system":platform.system(),"architecture":platform.machine(),
            "compiler":cmd(os.environ.get("CC","cc"),"--version").decode().splitlines()[0],
            "method":"Both registered decoders use one thread. File reads, codec setup, a priming key when required and a warm trace are outside each interval. The interval includes avcodec_send_packet, avcodec_receive_frame, a three-pixel result sum and releasing or retaining the output through the next call. Rows are matched AB/BA pairs, nanoseconds per frame; lower is faster.",
            "scope":"Initial stock QTRLE RGB24 implementation and the checked two-pass source; no disk I/O or ffmpeg CLI processing in the timed interval.",
            "observations":rows,"aggregate_timed_ns":totals,
            "observed_frame_decodes":sum(r["frames_per_observation"]*2*len(r["paired_ns_per_frame"]) for r in rows)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","time"))
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--rounds",type=int,default=12)
    p.add_argument("--cpu-label")
    p.add_argument("--report",type=Path,required=True)
    args=p.parse_args();root=args.out.resolve();work=root/"bench"
    if args.rounds<2 or args.rounds%2: p.error("--rounds must be even and at least two")
    info=prepare(root,work) if args.mode=="prepare" else time_traces(root,work,args.rounds,args.cpu_label)
    args.report.write_text(json.dumps(info,indent=2)+"\n")
    print(args.report)

