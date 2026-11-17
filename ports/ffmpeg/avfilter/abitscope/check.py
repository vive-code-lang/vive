"""Compare RGBA bit bars and a scrolling trace for all negotiated sample widths."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def data(depth, channels, count):
    out=bytearray()
    mask=(1<<depth)-1
    for i in range(count):
        for c in range(channels):
            words=(0,mask,1<<(i%depth),0xaaaaaaaaaaaaaaaa,0x5555555555555555,
                   (i*(c+3)*6980337)^(0x7ff0000000000000>>(64-depth)))
            out.extend((words[(i//53+c)%6]&mask).to_bytes(depth//8,"little"))
    return out


def render(exe, source, raw, planar, rate, ch, step, opt, mux):
    graph=f"[0:a]aformat={planar},asetnsamples=n={step}:p=0,asetpts='PTS+71+19*gte(N,651)',abitscope={opt}[v]"
    return subprocess.run([exe,"-v","error","-nostdin","-copyts","-filter_complex_threads","1",
                           "-f",raw,"-ar",str(rate),"-ac",str(ch),"-i","pipe:0","-filter_complex",graph,
                           "-map","[v]","-c:v","rawvideo","-threads:v","1","-pix_fmt","rgba","-fps_mode","passthrough",
                           "-enc_time_base:v","filter","-f",mux,"pipe:1"],input=source,capture_output=True)


def compare(stock, selected):
    cases=(
        ("u8","u8p",8,1,8000,1949,79,117,55,"r=32:colors=orange"),
        ("s16le","s16p",16,2,11025,4193,171,257,103,"r=30000/1001:colors=red|blue@0.4"),
        ("s32le","s32p",32,3,16000,4613,77,197,7,"m=trace:r=60:colors=green|badcolour"),
        ("f32le","fltp",32,2,8000,3157,213,263,195,"r=45:colors=white|gold"),
        ("f64le","dblp",64,2,8000,3291,191,271,5,"m=trace:r=30000/1001:colors=red|navy"),
        ("s32le","s64p",32,2,11025,3311,93,199,209,"r=80:colors=blue|magenta"),
        ("s16le","s16p",16,6,8000,2033,41,7,9,"m=trace:r=40:colors=cyan"),
        ("f64le","dblp",64,2,48000,821,97,1,7,"m=bars:colors=white"),
    )
    images=streams=0
    for raw,planar,bits,ch,rate,count,step,w,h,options in cases:
        opt=f"s={w}x{h}:{options}"
        source=data(bits,ch,count)
        for mux in ("rawvideo","framecrc"):
            outputs=[]
            for exe in (stock,selected):
                run=render(exe,source,raw,planar,rate,ch,step,opt,mux)
                if run.returncode:
                    raise ValueError(f"{raw} {opt} exit {run.returncode}: {run.stderr[-900:]!r}")
                outputs.append(run.stdout)
            a,b=outputs
            if a!=b:
                at=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
                raise ValueError(f"{planar} {opt} {mux} differs at byte {at} ({len(a)}/{len(b)})")
            if mux=="rawvideo":
                if not a or len(a)%(w*h*4):raise ValueError(f"{planar} {opt}: invalid frame sizes")
                images+=len(a)//(w*h*4)
            streams+=1
    for opt in ("mode=missing","r=0","s=0x19"):
        pair=[render(exe,data(16,1,37),"s16le","s16p",8000,1,41,opt,"rawvideo") for exe in (stock,selected)]
        if not pair[0].returncode or pair[0].returncode!=pair[1].returncode or any(r.stdout for r in pair):
            raise ValueError(f"{opt}: options refusals differ")
    print(f"abitscope: {images} exact images in {streams} RGBA/framecrc streams and three refusals")


def compare_held(stock, selected):
    from upstream.api_client import build_test_client

    observed = []
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock, selected):
            client = build_test_client(exe.resolve().parent, Path(__file__).with_name("held.c"), Path(scratch)/"bits")
            observed.append(subprocess.check_output([client]).splitlines())
    a,b = observed
    if not a or a != b:
        i = next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
        previous = next((row for row in reversed(a[:i+1]) if row.startswith(b"case ")), b"")
        raise ValueError(f"retained abitscope {previous!r}, record {i}: {a[i:i+1]} / {b[i:i+1]}")
    images = sum(row.startswith(b"picture ") for row in a)
    print(f"abitscope: {images} exact held-picture, input and timestamp observations across four rounding modes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native",action="store_true")
    args=p.parse_args()
    compare(args.stock,args.selected)
    if args.native:
        compare_held(args.stock,args.selected)
