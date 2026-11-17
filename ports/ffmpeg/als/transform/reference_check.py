"""Encode fresh audio with MPEG-4 ALS RM23 and compare all original sample bits."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import math
from pathlib import Path
import random
import struct
import subprocess
import zlib


def wave(pcm, channels, floating):
    width = 4 if floating else 2
    block = channels * width
    fmt = struct.pack("<HHIIHH", 3 if floating else 1, channels, 48000, 48000*block, block, width*8)
    return b"RIFF" + struct.pack("<I", 36+len(pcm)) + b"WAVEfmt " + struct.pack("<I", len(fmt)) + fmt + b"data" + struct.pack("<I", len(pcm)) + pcm


def payload(data):
    at = 12
    while at+8 <= len(data):
        size = int.from_bytes(data[at+4:at+8],"little")
        if data[at:at+4] == b"data": return data[at+8:at+8+size]
        at += 8+size+(size & 1)
    raise ValueError("No WAV data chunk")


def source(profile, channels, floating):
    rng = random.Random(9345)
    raw = bytearray()
    for i in range(5200):
        for ch in range(channels):
            x = math.sin((i+ch*3)*.01613)*.371 + math.sin((i%391+ch)*.51)*.017 if i%223>15 else 0
            if profile == "dyadic":
                x = (i%127-60)*.015625 if i%7 else 0
            elif profile == "random":
                x = (rng.getrandbits(23)/(1<<22)-1)*2**(-ch-i%17) if i%7 else 0
            raw.extend(struct.pack("<f",x) if floating else struct.pack("<h",int(x*32000)))
    return raw


def check(reference, stock, checked, out, samples=None):
    jobs = []
    for name,ch,floating in (("intmono",1,False),("intstage",6,False),("sine",2,True),("dyadic",2,True),("random",2,True)):
        pcm = source(name,ch,floating)
        if floating:
            opts = [("-f"+str(i),*(["1.75"] if i>=6 else [])) for i in range(8)]
            opts += [("-f7","1.75","-r0"),("-f1","-r0")]
        else:
            opts = [("-s6",),("-t6",),("-g2","-s3"),("-b",),("-i",)] if ch>1 else [("-b",),("-p",)]
        jobs.extend((name,ch,floating,pcm,opt) for opt in opts)
    def one(job):
        name,ch,floating,original,opt=job
        label=name+"-"+"-".join(x.lstrip("-") for x in opt)
        d=out/label;d.mkdir(parents=True,exist_ok=True)
        (d/"input.wav").write_bytes(wave(original,ch,floating))
        def run(argv):return subprocess.run(argv,cwd=d,capture_output=True,check=True)
        ra=[] if "-r0" in opt else ["-r-1"]
        run([reference,"-n1024",*ra,*opt,"input.wav","stream.mp4"])
        run([reference,"-x","stream.mp4","reference.wav"])
        assert payload((d/"reference.wav").read_bytes())==original,label
        fmt="f32le" if floating else "s16le"
        def dec(exe,flag):
            return run([exe,"-v","error","-err_detect",flag,"-i","stream.mp4","-c:a","pcm_"+fmt,"-f",fmt,"pipe:1"]).stdout
        baseline=dec(stock,"0")
        for flag in ("0","crccheck+explode"):
            result=dec(checked,flag)
            if result!=original:
                first=next((i for i,(a,b) in enumerate(zip(result,original)) if a!=b),min(len(original),len(result)))
                raise AssertionError((label,flag,"first differing byte",first,len(result),len(original)))
        return dict(case=label,bytes=len(original),stock_exact=baseline==original,checked_exact=True)
    with ThreadPoolExecutor() as pool: rows=list(pool.map(one,jobs))
    if samples is not None:
        # This independently distributed conformance stream carries the older
        # wire order. Its own ALS configuration stores the original PCM CRC.
        sample=samples/"lossless-audio/als_07_2ch192k32bF.mp4"
        args=["-v","error","-err_detect","crccheck+explode","-i",sample,"-c:a","pcm_f32le","-f","f32le","pipe:1"]
        result=subprocess.run([checked,*args],capture_output=True,check=True)
        assert not result.stderr and len(result.stdout)==23_002_704
        assert zlib.crc32(result.stdout)==0xd5b3d840
        baseline=subprocess.run([stock,*args],capture_output=True,check=True)
        (out/"legacy07.json").write_text(json.dumps({"stock_bytes":len(baseline.stdout),
            "checked_bytes":len(result.stdout),"pcm_crc32":"d5b3d840"},indent=2)+"\n")
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
    print(f"{len(rows)} RM23 round trips, all input PCM bytes reproduced with and without strict CRC. Pinned stock exact on {sum(row['stock_exact'] for row in rows)}.")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reference",required=True,type=Path)
    p.add_argument("--stock",required=True,type=Path)
    p.add_argument("--checked",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--samples",type=Path,help="also check the legacy floating ALS corpus stream")
    a=p.parse_args()
    check(a.reference.resolve(),a.stock.resolve(),a.checked.resolve(),a.out.resolve(),a.samples.resolve() if a.samples else None)
