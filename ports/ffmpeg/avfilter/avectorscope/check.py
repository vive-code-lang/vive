"""Compare the registered stereo vectorscope's projections, live controls and video clocks."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile


def signal(raw, count, exceptional):
    pairs=bytearray()
    for i in range(count):
        if raw=="f32le":
            x=math.sin(i/9.3)*(.29 if i//91%2 else .77)
            y=math.cos(i/13.1)*(.91 if i//73%3 else .37)
            if exceptional and i%49==0:
                bits=(0x7fc01357,0xff800000,0x7f800000,0xbf733333,0x4e000000)
                pairs.extend(struct.pack("<II",bits[i//49%5],bits[(i//49+1)%5]))
            else:
                pairs.extend(struct.pack("<ff",x,y))
        else:
            x=((i*667)%65536)-32768
            y=((i*983+7337)%65536)-32768
            pairs.extend(struct.pack("<hh",x,y))
    return pairs


def render(exe, data, raw, rate, partition, stages, mux, threads):
    graph=f"[0:a]asetnsamples=n={partition}:p=0,asetpts='PTS+107+63*gte(N,701)',{stages}[v]"
    return subprocess.run([exe,"-v","error","-nostdin","-copyts","-filter_complex_threads",str(threads),"-f",raw,
                           "-ar",str(rate),"-ac","2","-i","pipe:0","-filter_complex",graph,"-map","[v]","-c:v","rawvideo",
                           "-threads:v","1","-pix_fmt","rgba","-enc_time_base:v","filter","-fps_mode","passthrough","-f",mux,"pipe:1"],
                          input=data,capture_output=True)


def compare(stock, selected):
    cases=(
        ("s16le",8000,2191,83,61,47,"r=29:mode=lissajous:draw=line:scale=lin",1,False),
        ("f32le",11025,3197,59,57,69,"r=30000/1001:mode=lissajous_xy:draw=aaline:scale=sqrt:mirror=xy:swap=0:zoom=.3",3,False),
        ("s16le",44100,3593,111,37,57,"r=39:mode=polar:draw=aaline:scale=cbrt:mirror=x:zoom=.4",2,False),
        ("f32le",16000,3853,257,67,35,"r=51:mode=polar:draw=line:scale=log:swap=0:zoom=1",2,False),
        ("s16le",8000,1941,51,31,63,"r=43:mode=lissajous_xy:draw=line:zoom=3.4:swap=0:rf=255:gf=255:bf=255:af=0",3,False),
        ("f32le",8000,1679,61,47,41,"r=39:mode=lissajous_xy:draw=dot:zoom=2.0:rf=0:gf=0:bf=0:af=30",1,True),
        ("f32le",11025,3317,117,65,51,"r=43:mode=polar:draw=dot:zoom=.2:ac=55:rc=217:gc=9:mirror=y",3,False),
    )
    streams=images=0
    def one(raw,rate,count,step,w,h,stages,threads,exceptional):
        nonlocal streams,images
        source=signal(raw,count,exceptional)
        for mux in ("rawvideo","framecrc"):
            out=[render(exe,source,raw,rate,step,stages,mux,threads) for exe in (stock,selected)]
            for run in out:
                if run.returncode:
                    raise ValueError(f"{stages} {raw} exit {run.returncode}: {run.stderr[-850:]!r}")
            a,b=(run.stdout for run in out)
            if a!=b:
                at=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
                frame=at//(4*w*h)
                raise ValueError(f"{stages} {raw} {mux}: byte {at} image {frame}, "
                                 f"({at//4%w},{at//4//w%h}): {a[at:at+4].hex()} / {b[at:at+4].hex()}")
            if mux=="rawvideo":
                if not a or len(a)%(4*w*h):raise ValueError(f"{stages} unexpected image size")
                images+=len(a)//(4*w*h)
            streams+=1
    for raw,rate,count,step,w,h,opts,threads,exceptional in cases:
        one(raw,rate,count,step,w,h,f"avectorscope=s={w}x{h}:{opts}",threads,exceptional)
    live=("asendcmd=c='0.03 avectorscope@V draw aaline;0.09 avectorscope@V mode polar;"
          "0.15 avectorscope@V scale sqrt;0.19 avectorscope@V zoom .3;0.27 avectorscope@V mirror xy;"
          "0.32 avectorscope@V gc 31',avectorscope@V=s=63x41:r=79")
    one("f32le",8000,3203,33,63,41,live,3,False)
    for opts in ("draw=other","zoom=11","mirror=7"):
        results=[render(exe,signal("f32le",73,False),"f32le",8000,27,"avectorscope="+opts,"rawvideo",1) for exe in (stock,selected)]
        if not results[0].returncode or results[0].returncode!=results[1].returncode or any(r.stdout for r in results):
            raise ValueError(f"{opts} differs on refusal")
    print(f"avectorscope: {images} exact RGBA frames in {streams} raw/framecrc streams, live commands and three refusals")


def compare_held(stock, selected):
    from upstream.api_client import build_test_client

    observed = []
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock, selected):
            client = build_test_client(exe.resolve().parent, Path(__file__).with_name("held.c"), Path(scratch)/"vectors")
            observed.append(subprocess.check_output([client]).splitlines())
    a,b = observed
    if not a or a != b:
        i = next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
        previous = next((row for row in reversed(a[:i+1]) if row.startswith(b"case ")), b"")
        raise ValueError(f"retained avectorscope {previous!r}, record {i}: {a[i:i+1]} / {b[i:i+1]}")
    images = sum(row.startswith(b"frame ") for row in a)
    print(f"avectorscope: {images} exact held-picture, input and timestamp observations across four rounding modes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native",action="store_true")
    args=p.parse_args()
    compare(args.stock,args.selected)
    if args.native:
        compare_held(args.stock,args.selected)
