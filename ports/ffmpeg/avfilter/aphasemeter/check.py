"""Compare the registered audio/video phase meter and its reported intervals."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def pcm(count, period, ieee):
    out=bytearray()
    for i in range(count):
        kind=i//period%6
        l=((i*13)%173-81)/128.
        r=(l,-l,0.,0.,l*.91,((i*19)%137-61)/83.)[kind]
        if kind==3:l=0.
        out.extend(struct.pack("<II",0x7fc00173,0xff800000) if ieee and i%193==0 else struct.pack("<ff",l,r))
    return out


def render(exe, data, rate, step, opts, video, side, mux, path):
    path.unlink(missing_ok=True)
    graph=f"[0:a]asetnsamples=n={step}:p=0,asetpts='PTS+59+73*gte(N,687)',aphasemeter={opts}[a]"+("[v]" if video else "")
    graph+=f";[a]ametadata=print:file='{path}'"
    if side=="audio":
        graph+="[result]"+(";[v]nullsink" if video else "")
        output="[result]"; codec=["-c:a","pcm_f32le"]
    else:
        graph+=",anullsink"; output="[v]"; codec=["-c:v","rawvideo","-threads:v","1","-pix_fmt","rgba","-fps_mode","passthrough"]
    p=subprocess.run([exe,"-nostdin","-v","info","-nostats","-copyts","-filter_complex_threads","1","-f","f32le","-ar",
                      str(rate),"-ac","2","-i","pipe:0","-filter_complex",graph,"-map",output,*codec,"-enc_time_base","filter",
                      "-f",mux,"pipe:1"],input=data,capture_output=True)
    reports=tuple(m[1] for line in p.stderr.splitlines() if (m:=re.search(rb"\] ((?:mono|out_phase)_(?:start|end): .*)$",line)))
    return p.returncode,p.stdout,path.read_bytes() if path.exists() else b"",reports,p.stderr


def compare(stock, selected):
    cases=((0,8000,3881,71,249,"video=0:phasing=1:duration=0.0125:angle=150:t=0.02",0,0,False),
           (0,11025,1933,73,173,"video=0:mpc=notacolor:phasing=1:d=0",0,0,True),
           (1,8000,5519,53,367,"video=1:phasing=1:r=59:s=91x23:d=0.035:t=0.05:mpc=red",91,23,False),
           (1,11025,4931,257,197,"video=1:phasing=1:r=30000/1001:s=33x7:d=0:mpc=navy@0.37:rc=17:gc=31",33,7,False),
           (1,8000,2921,197,109,"video=1:s=1x1:r=40:mpc=none:phasing=0",1,1,True),
           (0,48000,0,131,211,"video=0:phasing=1:d=0",0,0,False))
    streams=images=tags=events=0
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"phase"
        for video,rate,count,step,period,opts,w,h,ieee in cases:
            data=pcm(count,period,ieee)
            outputs=[("audio","f32le"),("audio","framecrc")]+([("video","rawvideo"),("video","framecrc")] if video else [])
            for side,mux in outputs:
                a,b=(render(e,data,rate,step,opts,video,side,mux,path) for e in (stock,selected))
                for run in (a,b):
                    if run[0]:raise ValueError(f"{opts} {side} exit {run[0]}: {run[-1][-800:]!r}")
                for label,x,y in zip(("frames","metadata","intervals"),a[1:4],b[1:4]):
                    if x!=y:
                        j=next((i for i,(u,v) in enumerate(zip(x,y)) if u!=v),min(len(x),len(y)))
                        raise ValueError(f"{opts} {side}/{mux} {label} at {j}: {x[j:j+22]!r} / {y[j:j+22]!r}")
                if side=="audio" and mux=="f32le":
                    if a[1]!=data:raise ValueError(f"{opts}: audio changed")
                    tags+=a[2].count(b"lavfi.aphasemeter.");events+=len(a[3])
                if mux=="rawvideo":
                    if not a[1] or len(a[1])%(w*h*4):raise ValueError(f"{opts}: partial picture")
                    images+=len(a[1])//(w*h*4)
                streams+=1
        for opt in ("video=1:mpc=notacolor","video=0:angle=60","video=1:s=0x15"):
            runs=[render(e,pcm(71,31,False),8000,17,opt,opt.startswith("video=1"),"audio","f32le",path) for e in (stock,selected)]
            if not runs[0][0] or runs[0][0]!=runs[1][0] or any(r[1] for r in runs):raise ValueError(f"{opt}: refusal differs")
    if not tags or not events:raise ValueError("no phase tags or interval reports")
    print(f"aphasemeter: {streams} exact streams, {images} RGBA frames, {tags} phase tags, {events} interval reports, three refusals")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path);p.add_argument("selected",type=Path);p.add_argument("--native",action="store_true")
    args=p.parse_args();compare(args.stock,args.selected)
    if args.native:
        from avfilter.aphasemeter.check_api import compare_held
        compare_held(args.stock,args.selected)
