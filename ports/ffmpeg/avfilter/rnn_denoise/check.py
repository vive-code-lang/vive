"""Compare the registered FFmpeg RNNoise filter, parameter reload and parser."""
import argparse
import math
from pathlib import Path
import random
import struct
import subprocess
import tempfile


def model(path, seed, sizes=(5,7,9,10), activations=(0,1,2,0,1,1)):
    dense, vad, noise, denoise = sizes
    layers = [(0,42,dense),(1,dense,vad),(1,dense+vad+42,noise),(1,vad+noise+42,denoise),
              (0,denoise,22),(0,vad,1)]
    rng = random.Random(seed)
    rows = ["rnnoise-nu model file version 1"]
    for (gru, m, n), act in zip(layers,activations):
        rows.append(f"{m} {n} {act} optional comment")
        for count in ([m*n*3,n*n*3,n*3] if gru else [m*n,n]):
            rows.append(" ".join(str(rng.randint(-43,43)) for _ in range(count)))
    path.write_text("\n".join(rows)+"\n")
    return path


def run(exe, pcm, channels, graph, mux, auto=True):
    opts = [] if auto else ["-noauto_conversion_filters"]
    return subprocess.run([exe, "-nostdin", "-hide_banner", "-nostats", "-loglevel", "error","-filter_threads","2",
                           *opts, "-f", "f32le", "-ar","48000","-ac",str(channels),"-i",pcm,
                           "-af",graph,"-c:a","pcm_f32le","-f",mux,"pipe:1"], capture_output=True)


def signal(path, channels, n):
    rng = random.Random(8963)
    words = bytearray()
    for i in range(n):
        for c in range(channels):
            hz = (173,713,1342,2173,3111,4403)[c]
            value = 0 if i<493 or (2177<i<2800 and not c%2) else .14*math.sin(2*math.pi*hz*i/48000)+rng.uniform(-.047,.047)
            words.extend(struct.pack("<f",value))
    path.write_bytes(words)


def compare(exes, pcm, channels, graph, mux):
    a,b = [run(exe,pcm,channels,graph,mux) for exe in exes]
    if a.returncode or b.returncode:
        raise ValueError(f"{graph}: exits {a.returncode}/{b.returncode}: {a.stderr!r} {b.stderr!r}")
    if a.stdout != b.stdout:
        if mux=="f32le":
            size = min(len(a.stdout),len(b.stdout))
            bad = [(j//4, a.stdout[j:j+4].hex(), b.stdout[j:j+4].hex()) for j in range(0,size,4)
                   if a.stdout[j:j+4]!=b.stdout[j:j+4]]
            raise ValueError(f"{graph}: {len(bad)}/{len(a.stdout)//4} words differ, first {bad[:1]}")
        raise ValueError(f"{graph}: FRAMECRC differs")
    return a.stdout


def check(exes, root):
    standard = model(root/"one.rnnn",7)
    other = model(root/"two.rnnn",89,(8,8,12,16),(2,0,1,2,1,2))
    outputs = records = 0
    for channels, samples, grain in [(1,7729,149),(2,6241,701),(6,1641,480)]:
        path = root/f"in-{channels}.f32";signal(path,channels,samples)
        for net,mix,extra in [(standard,1,""),(standard,0,""),(other,-.25,""),(other,.63,":enable='not(between(n,2,4))'")]:
            graph=f"aformat=sample_fmts=fltp,asetnsamples=n={grain}:p=0,arnndn=m={net}:mix={mix}{extra}"
            compare(exes,path,channels,graph,"f32le")
            crc=compare(exes,path,channels,graph,"framecrc")
            outputs+=2;records+=sum(l.startswith(b"0,") for l in crc.splitlines())
        cmd=f"asendcmd=c='0.041 arnndn model {other};0.082 arnndn mix .35'"
        compare(exes,path,channels,f"aformat=sample_fmts=fltp,{cmd},arnndn=m={standard}","f32le")
        outputs+=1
    bad=[]
    for name,contents in [("version","rnnoise-nu model file version 2\n"),("bad","rnnoise-nu model file version 1\n42 nope 1\n"),("long","rnnoise-nu model file version 1\n42 129 1\n"),("truncated",standard.read_text()[:800])]:
        f=root/f"{name}.rnnn";f.write_text(contents);bad.append((f"arnndn=m={f}",True))
    bad.extend([("arnndn",True),(f"arnndn=m={root/'missing.rnnn'}",True),(f"arnndn=m={standard}",False)])
    for graph,auto in bad:
        a,b=[run(exe,root/"in-1.f32",1,graph,"f32le",auto) for exe in exes]
        if not a.returncode or a.returncode!=b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{graph}: expected same refusal, got {a.returncode}/{b.returncode}")
    print(f"{outputs} identical RNNoise PCM/FRAMECRC outputs, {records} frame records and {len(bad)} matched refusals")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path);parser.add_argument("vive",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check((args.stock.resolve(),args.vive.resolve()),Path(tmp))
