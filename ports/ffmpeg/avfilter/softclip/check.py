"""Compare the nine registered transfer curves, oversampling history and AVFrame behavior."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile

from upstream.api_client import build_test_client

TYPES = ("hard","tanh","atan","cubic","exp","alg","quintic","sin","erf")


def input_pcm(width, channels, count):
    fmt = "f" if width==4 else "d"
    samples = []
    for i in range(count):
        for ch in range(channels):
            a = (0.0,-0.0,.61,-.61,.915,-.915,1.25,-1.25)[i % 8] if i < 19 else 1.35 * math.sin((i+19*ch)/(3.67+ch))
            samples.append(a)
    return struct.pack(f"<{len(samples)}{fmt}",*samples)


def run(exe, width, count, channels, factor, graph, mux, data=None):
    raw,planar=("f32le","fltp") if width==4 else ("f64le","dblp")
    stages=f"aformat={planar},asetnsamples=n={factor}:p=0,asetpts=PTS+91,{graph}"
    return subprocess.run([exe,"-hide_banner","-nostats","-nostdin","-v","error","-filter_threads","2",
                           "-copyts","-f",raw,"-ar","11025","-ac",str(channels),"-i","pipe:0","-af",stages,
                           "-enc_time_base:a","filter","-c:a","pcm_"+raw,"-f",mux,"pipe:1"],
                          capture_output=True,input=input_pcm(width,channels,count) if data is None else data)


def check(stock,selected):
    cases=[]
    factors=(1,2,3,5,7,8,16,31,64)
    for i,name in enumerate(TYPES):
        cases.append((731,2,31,f"asoftclip=type={name}:threshold=.61:param=.79:output=.883:oversample=1"))
        cases.append((499,3,43,f"asoftclip=type={name}:threshold=.71:param=1.09:output=1.423:oversample={factors[(i+3)%len(factors)]}"))
    cases+= [(113,1,1,"asoftclip=oversample=64:type=exp"),(1731,2,27,
        "asendcmd=c='0.03 asoftclip@A oversample 3;0.06 asoftclip@A type quintic;0.08 asoftclip@A oversample 7;"
        "0.1 asoftclip@A output .43;0.12 asoftclip@A oversample 3',asoftclip@A=type=cubic:oversample=2"),
        (871,1,23,"asoftclip=oversample=5:type=atan:enable='between(t,.02,.046)'")]
    streams=samples=clock=0
    for width in (4,8):
        raw="f32le" if width==4 else "f64le"
        for n,channels,block,graph in cases:
            for mux in (raw,"framecrc"):
                a,b=(run(exe,width,n,channels,block,graph,mux) for exe in (stock,selected))
                if a.returncode or b.returncode:
                    raise ValueError(f"{graph} {mux} exited {a.returncode}/{b.returncode}: {a.stderr[-160:]!r} {b.stderr[-160:]!r}")
                if a.stdout!=b.stdout:
                    k=next((k for k,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x!=y),min(len(a.stdout),len(b.stdout)))
                    at=k//width*width
                    raise ValueError(f"{graph} {mux} differs at byte {k}: {a.stdout[at:at+width].hex()} / {b.stdout[at:at+width].hex()}")
                if mux==raw:
                    if len(a.stdout)!=n*channels*width:raise ValueError(f"{graph}: missing audio")
                    samples+=n*channels
                else:
                    clock+=sum(line.startswith(b"0,") for line in a.stdout.splitlines())
                streams+=1
    # Distinct NaN payloads can meet the prior delay state across AVFrames.
    for width,raw,fmt,mask,values in (
        (4,"f32le","I",0x80000000,(0x7fc00173,0x7f800109,0x7fc000a5)),
        (8,"f64le","Q",0x8000000000000000,(0x7ff8000000000173,0x7ff0000000000109,0x7ff80000000000a5)),
    ):
        n=641
        data=bytearray(input_pcm(width,1,n))
        for i in range(0,n,11):
            word=values[(i//11)%len(values)] ^ (mask if i & 1 else 0)
            struct.pack_into("<"+fmt,data,i*width,word)
        for name in ("hard","tanh","atan","alg","quintic"):
            graph=f"asoftclip=type={name}:oversample=3:threshold=.67"
            a,b=(run(exe,width,n,1,37,graph,raw,data) for exe in (stock,selected))
            if a.returncode or b.returncode or a.stdout!=b.stdout:
                k=next((k for k,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x!=y),0)//width
                raise ValueError(f"{name} {raw}: mixed NaN recurrence at sample {k}")
            streams+=1
            samples+=n
    for opt in ("type=unknown","oversample=65","threshold=0","param=.001"):
        a,b=(run(exe,8,27,1,3,"asoftclip="+opt,"f64le") for exe in (stock,selected))
        if not a.returncode or a.returncode!=b.returncode or a.stdout or b.stdout:raise ValueError(f"{opt}: refusal differs")
    print(f"asoftclip: {streams} matching PCM/framecrc outputs, {samples} samples, {clock} frame records, four refused options")


def native(stock,selected):
    with tempfile.TemporaryDirectory() as tmp:
        outputs=[]
        for exe in (stock,selected):
            probe=build_test_client(exe.resolve().parent,Path(__file__).with_name("live.c"),Path(tmp)/"clip-graph")
            outputs.append(subprocess.check_output([probe]))
    a,b=outputs
    pos=records=0
    while pos < len(a):
        mode,curve,factor,width=struct.unpack_from("=4I",a,pos)
        end=pos+16+73*width
        if a[pos:end]!=b[pos:end]:
            first=next((k for k,(x,y) in enumerate(zip(a[pos+16:end],b[pos+16:end])) if x!=y),0)//width
            at=pos+16+first*width
            raise ValueError(f"round {mode} curve {curve} oversample {factor} width {width} sample {first}: {a[at:at+width].hex()} / {b[at:at+width].hex()}")
        pos=end
        records+=1
    if not records or len(a)!=len(b):raise ValueError("incomplete held-frame records")
    print(f"asoftclip: {records} matching retained planes across four rounding modes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native",action="store_true")
    args=p.parse_args()
    check(args.stock,args.selected)
    if args.native:native(args.stock,args.selected)
