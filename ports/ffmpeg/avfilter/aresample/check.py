"""Compare the registered audio resampler, negotiated output, timestamps and drain."""
import argparse
import math
from pathlib import Path
import struct
import subprocess


FORMATS = {"u8":("B",128), "s16le":("h",32767), "s32le":("i",2147483647),
           "f32le":("f",1), "f64le":("d",1)}
CHANNELS = {"mono":1,"stereo":2,"2.1":3,"5.1":6}


def pcm(fmt,layout,count):
    code, scale = FORMATS[fmt]
    out = bytearray()
    for i in range(count):
        for ch in range(CHANNELS[layout]):
            x=.86 * math.sin(i * (ch + 1) / 6.7) + .09 * math.cos(i / 2.2)
            v=x if code in "fd" else round(x*scale) + (128 if code=="B" else 0)
            out.extend(struct.pack("<"+code,v))
    return out


def encode(exe,src,dst,rate,layout,n,chunk,graph,dest,clock="PTS+27"):
    stages=f"asetnsamples=n={chunk}:p=0,asetpts='{clock}',{graph}"
    return subprocess.run([exe,"-hide_banner","-nostats","-nostdin","-v","error","-copyts","-filter_threads","1",
                           "-f",src,"-ar",str(rate),"-channel_layout",layout,"-i","pipe:0","-af",stages,
                           "-enc_time_base:a","filter","-c:a","pcm_"+dst,"-f",dest,"pipe:1"],
                          capture_output=True,input=pcm(src,layout,n))


def check(stock,selected):
    setups = (
        ("s16le","s16le",44100,"stereo",4671,37,"aresample=48000","PTS+27"),
        ("f64le","s16le",48000,"5.1",7623,111,"aresample=osr=11025:osf=s16:ochl=stereo","PTS-442"),
        ("f32le","s32le",11025,"mono",2511,19,"aresample=192000:osf=s32:dither_method=triangular","PTS+27"),
        ("u8","f64le",8000,"2.1",901,1,"aresample=44100:ochl=mono:osf=dblp:filter_size=96","PTS+11"),
        ("s32le","f32le",44100,"stereo",11281,411,"aresample=32000:osf=fltp:filter_type=kaiser:kaiser_beta=7","PTS+194"),
        ("f64le","f64le",16000,"stereo",13,1,"aresample=192000:filter_size=64","PTS+37"),
        ("f64le","f64le",16000,"stereo",0,13,"aresample=192000","PTS"),
        ("s16le","s16le",48000,"mono",993,43,"aresample","PTS+77"),
        ("s16le","s16le",8000,"stereo",13117,47,
         "aresample=48000:async=1000:min_hard_comp=.025:first_pts=0","PTS+gte(N,4720)*2131"),
        ("s16le","s16le",11025,"stereo",5127,317,
         "aresample=48000:async=1:first_pts=-37","PTS-650"),
        ("f32le","s16le",24000,"mono",974,83,
         "aformat=sample_rates=44100:sample_fmts=s16:channel_layouts=stereo","PTS+11"),
    )
    streams = records = bytes_out = 0
    for src,dst,rate,layout,n,chunk,graph,clock in setups:
        for mux in (dst,"framecrc"):
            a,b=(encode(exe,src,dst,rate,layout,n,chunk,graph,mux,clock) for exe in (stock,selected))
            if a.returncode or b.returncode:
                raise ValueError(f"{graph} {mux} exited {a.returncode}/{b.returncode}: {a.stderr[-300:]!r} {b.stderr[-300:]!r}")
            if a.stdout!=b.stdout:
                i=next((i for i,(x,y) in enumerate(zip(a.stdout,b.stdout)) if x!=y),
                       min(len(a.stdout),len(b.stdout)))
                raise ValueError(f"{graph} {mux} differs at byte {i}: {len(a.stdout)}/{len(b.stdout)}")
            if mux==dst:
                bytes_out+=len(a.stdout)
            else:
                records+=sum(line.startswith(b"0,") for line in a.stdout.splitlines())
            streams+=1
    for graph in ("aresample=osr=-5","aresample=osf=invalid_sample_format","aresample=ochl=invalid_layout"):
        a,b=(encode(exe,"s16le","s16le",8000,"mono",31,13,graph,"s16le") for exe in (stock,selected))
        if not a.returncode or a.returncode!=b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{graph}: configuration refusal differs")
    print(f"aresample: {streams} matching PCM/framecrc streams, {bytes_out} PCM bytes, "
          f"{records} frame records, three rejected configurations")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("selected",type=Path)
    args=parser.parse_args()
    check(args.stock,args.selected)
