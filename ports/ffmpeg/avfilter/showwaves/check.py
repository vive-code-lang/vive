"""Compare the registered streaming and single-picture waveform filters."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def pcm(channels, count):
    samples = bytearray()
    for i in range(count):
        for ch in range(channels):
            value = (i*(311+ch*97)+ch*137)%65536 - 32768 if i%8 else (32767 if ch%2 else -32768)
            samples.extend(struct.pack("<h", value))
    return samples


def render(exe, raw, channels, rate, split, name, options, fmt, mux):
    graph = (f"[0:a]asetnsamples=n={split}:p=0,asetpts='PTS+317+53*gte(N,777)',"
             f"{name}={options},format={fmt}[v]")
    return subprocess.run([exe,"-v","error","-nostdin","-copyts","-filter_complex_threads","1","-f","s16le",
                           "-ar",str(rate),"-ac",str(channels),"-i","pipe:0","-filter_complex",graph,"-map","[v]",
                           "-c:v","rawvideo","-threads:v","1","-pix_fmt",fmt,"-fps_mode","passthrough",
                           "-enc_time_base:v","filter","-f",mux,"pipe:1"],input=raw,capture_output=True)


def compare(stock, selected):
    cases = (
        (0,2,8000,3829,173,49,35,"r=24000/1001:mode=p2p:colors=red|gold@0.5","rgba"),
        (0,3,11025,3873,107,37,45,"n=5/3:split_channels=1:mode=line:scale=log:colors=blue","rgba"),
        (0,1,8000,1391,59,43,33,"n=1/3:mode=cline:scale=sqrt:draw=full","gray"),
        (0,2,44100,2337,389,67,39,"n=6:mode=point:scale=cbrt:draw=full:colors=cyan|red","rgba"),
        (0,6,8000,1579,79,35,31,"n=11/7:split_channels=1:mode=p2p:scale=sqrt","gray"),
        (0,1,16000,4091,337,93,51,"r=30000/1001:mode=line:scale=lin:colors=badcolour","rgba"),
        (1,2,8000,3829,113,73,45,"split_channels=1:filter=peak:scale=sqrt:draw=full:colors=red|blue","rgba"),
        (1,3,11025,1911,97,41,37,"filter=average:scale=cbrt:colors=orange|lime","rgba"),
        (1,2,48000,179,57,13,32,"split_channels=1:filter=peak:scale=log","gray"),
        (1,1,11025,173,191,173,23,"filter=average:draw=full","gray"),
        (1,1,8000,97,111,43,29,"filter=peak:scale=lin","rgba"),
    )
    streams = pictures = 0
    for single,ch,rate,count,split,w,h,opts,fmt in cases:
        name = "showwavespic" if single else "showwaves"
        settings=f"size={w}x{h}:{opts}"
        source=pcm(ch,count)
        for mux in ("rawvideo","framecrc"):
            data=[]
            for exe in (stock, selected):
                run=render(exe,source,ch,rate,split,name,settings,fmt,mux)
                if run.returncode:
                    raise ValueError(f"{name} {settings} exit {run.returncode}: {run.stderr[-900:]!r}")
                data.append(run.stdout)
            a,b=data
            if a!=b:
                i=next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
                raise ValueError(f"{name} {settings} {fmt} {mux} first differs at {i}, sizes {len(a)}/{len(b)}")
            if mux=="rawvideo":
                size=w*h*(4 if fmt=="rgba" else 1)
                if not a or len(a)%size or single and len(a)!=size:
                    raise ValueError(f"{name} {settings}: {len(a)} bytes at {size} bytes per image")
                pictures+=len(a)//size
            streams+=1
    for name,n,opts,msg in (("showwavespic",17,"s=32x21",b"Too few samples"),
                            ("showwaves",173,"s=25x31:n=1/1000",None),("showwaves",173,"s=25x31:scale=missing",None)):
        pair=[render(e,pcm(1,n),1,8000,37,name,opts,"rgba","rawvideo") for e in (stock,selected)]
        if (pair[0].returncode!=pair[1].returncode or any(r.stdout for r in pair)
                or msg and any(msg not in r.stderr for r in pair) or not msg and not pair[0].returncode):
            raise ValueError(f"{name} {opts}: refusal differs")
    print(f"showwaves/showwavespic: {pictures} exact RGBA/gray images in {streams} raw/framecrc streams, three refusals")


def compare_held(stock, selected):
    from upstream.api_client import build_test_client

    rows=[]
    with tempfile.TemporaryDirectory() as tmp:
        for exe in (stock,selected):
            probe=build_test_client(exe.resolve().parent,Path(__file__).with_name("held.c"),Path(tmp)/"waveform")
            rows.append(subprocess.check_output([probe]).splitlines())
    a,b=rows
    if not a or a!=b:
        j=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        case=next((x for x in reversed(a[:j+1]) if x.startswith(b"case ")),b"")
        raise ValueError(f"{case!r} held waveform {j}: {a[j:j+1]} / {b[j:j+1]}")
    images=sum(line.startswith(b"image ") for line in a)
    print(f"showwaves/showwavespic: {images} retained images and 16 input-reference lifetimes matched in four rounding modes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    p.add_argument("--native",action="store_true")
    args=p.parse_args()
    compare(args.stock,args.selected)
    if args.native:
        compare_held(args.stock,args.selected)
