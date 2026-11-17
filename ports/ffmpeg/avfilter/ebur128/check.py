"""Compare registered EBU R128 PCM, clocks, metadata and loudness reports."""
from array import array
import argparse
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def pcm(rate, channels, count, pattern):
    values = array("d")
    for i in range(count):
        segment = i // (rate // 3)
        for ch in range(channels):
            gain = (0, .0003, .12, .85, .03, 1.04, .55)[(segment+ch) % 7]
            sample = gain * math.sin((i+23*ch) * 2 * math.pi * (231+83*ch) / rate)
            if pattern == "overflow":
                sample = 1e155 * math.sin(i * (ch + 1) / 17.)
            values.append(0. if pattern == "silence" else sample)
    if sys.byteorder != "little":
        values.byteswap()
    return values.tobytes()


def audio(exe,path,data,rate,channels,block,settings,mux):
    layout = {1:"mono",2:"stereo",3:"2.1",6:"5.1"}[channels]
    stages = (f"asetnsamples=n={block}:p=0,asetpts=PTS+91,ebur128={settings},"
              f"ametadata=mode=print:file={path.as_posix()}")
    cmd = [exe,"-nostdin","-hide_banner","-nostats","-v","info","-filter_threads","1","-copyts",
           "-f","f64le","-ar",str(rate),"-ac",str(channels),"-channel_layout",layout,"-i","pipe:0",
           "-af",stages,"-enc_time_base:a","filter","-c:a","pcm_f64le","-f",mux,"pipe:1"]
    run = subprocess.run(cmd,input=data,capture_output=True)
    if run.returncode:
        raise ValueError(f"{settings} ({rate} Hz): exit {run.returncode}, {run.stderr[-1800:]!r}")
    lines = [s[s.find(b"t: "):] for s in run.stderr.splitlines() if b"TARGET:" in s and b"t: " in s]
    end = re.search(rb"Summary:\s*\n(.*)",run.stderr,re.S)
    labels = (b"Integrated loudness:", b"I:", b"Threshold:", b"Loudness range:", b"LRA:", b"LRA low:",
              b"LRA high:", b"Sample peak:", b"True peak:", b"Peak:")
    report = tuple(s.strip() for s in end[1].splitlines() if s.strip().startswith(labels)) if end else ()
    meta = path.read_bytes() if path.exists() else b""
    path.unlink(missing_ok=True)
    return run.stdout,meta,lines,report


def check(stock,selected):
    cases = (
        (8000,1,32841,257,"metadata=1:peak=sample:dualmono=1:panlaw=-4.2:framelog=info","signal"),
        (11025,2,36419,919,"metadata=1:peak=sample+true:scale=relative:target=-20:framelog=info","signal"),
        (48000,2,168113,13007,"peak=sample:framelog=info:target=-16","signal"),
        (8000,6,36817,1103,"metadata=1:peak=sample:framelog=info","signal"),
        (8000,3,26879,287,"peak=true:metadata=1:framelog=info","signal"),
        (8000,1,28073,378,"metadata=1:peak=sample+true:dualmono=1:framelog=quiet","silence"),
        (44100,2,101,29,"metadata=1:peak=sample+true:framelog=info","signal"),
        (48000,1,0,101,"metadata=1:peak=sample:framelog=info","silence"),
        (8000,1,32011,313,"metadata=1:framelog=info","overflow"),
    )
    streams=samples=ticks=tags=clocks=0
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"metadata"
        for rate,ch,count,block,settings,pattern in cases:
            data=pcm(rate,ch,count,pattern)
            for mux in ("f64le","framecrc"):
                a,b=(audio(exe,path,data,rate,ch,block,settings,mux) for exe in (stock,selected))
                for label,x,y in zip(("PCM/timing","metadata","tick log","summary"),a,b):
                    if x!=y:
                        if label=="PCM/timing" and mux=="f64le":
                            raise ValueError(f"{settings}: PCM differs, {len(x)}/{len(y)} bytes")
                        x,y=(z.splitlines() if isinstance(z,bytes) else z for z in (x,y))
                        i=next((i for i,(u,v) in enumerate(zip(x,y)) if u!=v),min(len(x),len(y)))
                        raise ValueError(f"{settings} {label} line {i}: {x[i:i+1]} / {y[i:i+1]}")
                out,meta,lines,summary=a
                if mux=="f64le":
                    if out!=data or (count and not summary):
                        raise ValueError(f"{settings}: missing input audio or summary")
                    samples+=len(out)//8
                    ticks+=len(lines)
                    tags+=len(meta.splitlines())
                else:
                    clocks+=sum(s.startswith(b"0,") for s in out.splitlines())
                streams+=1
    print(f"ebur128: {streams} registered audio outputs, {samples} untouched samples, {clocks} frame records, "
          f"{ticks} report lines and {tags} metadata lines matched")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("selected",type=Path)
    args=p.parse_args()
    check(args.stock,args.selected)
