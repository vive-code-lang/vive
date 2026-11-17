"""Compare registered TAK decoder/DSP objects with the pinned stock libavcodec."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link
from upstream.native_probe import recipe
from upstream.packages.tak_decode import library
from tak.decoder.fixtures import corpus, raw


def build(stock, out, native):
    source = (stock / "src").resolve()
    patched = out / "src"
    output = out / "link"
    units = ("libavcodec/takdec", "libavcodec/takdsp")
    for unit in units:
        path = Path(unit + ".c")
        (patched / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / path, patched / path)
    subprocess.run(["git", "apply", "--exclude=configure", HERE / "registered.patch"], cwd=patched,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    objects = []
    archive = library(output, native, recipe(stock,"src/"+units[0]+".c",units[0]+".o")[0], PORT.parents[1]/"core/runtime")
    for unit in units:
        obj = out / (Path(unit).name + ".o")
        cmd = recipe(stock, "src/" + unit + ".c", unit + ".o")
        cmd[1:1] = ["-DCONFIG_LIBVIVE_TAK_DECODE=1", "-I", output, "-I", source / "libavcodec"]
        cmd[cmd.index("-o")+1] = obj
        cmd[cmd.index("-MF")+1] = obj.with_suffix(".d")
        cmd[-1] = patched / (unit + ".c")
        subprocess.run(cmd, cwd=stock, check=True)
        objects.append(obj)
    objects.append(archive)
    # Only the API probes intercept the actual decoder scratch reservation.
    # The ffmpeg executable below uses the unmodified allocation boundary.
    for tag, selected in (("stock", []), ("surface", objects[1:])):
        unit = units[0]
        api_obj = out/(tag+"-alloc.o")
        cc = recipe(stock,"src/"+unit+".c",unit+".o")
        cc[1:1] = ["-Dav_fast_malloc=tak_test_fast_malloc", "-I", output, "-I", source/"libavcodec"]
        tree = source if tag=="stock" else patched
        if tag=="surface": cc.insert(1,"-DCONFIG_LIBVIVE_TAK_DECODE=1")
        cc[cc.index("-o")+1] = api_obj
        cc[cc.index("-MF")+1] = api_obj.with_suffix(".d")
        cc[-1] = tree/(unit+".c")
        subprocess.run(cc,cwd=stock,check=True)
        extra = [api_obj,*selected]
        cmd = client_link(stock)
        at = cmd.index("ffprobe_g")
        cmd[at:at+1] = [out/tag, "-std=c11", "-D_DARWIN_C_SOURCE", "-I", stock, "-I", source, HERE/"api.c", *extra]
        subprocess.run(cmd, cwd=stock, check=True)
    cmd = recipe(stock, "fftools/ffmpeg.o", "ffmpeg_g")
    at = next(i for i,t in enumerate(cmd) if t.startswith("-lav"))
    cmd[at:at] = objects
    cmd[cmd.index("-o")+1] = out / "ffmpeg"
    subprocess.run(cmd, cwd=stock, check=True)
    return out/"stock",out/"surface"


def observe(exe, packets, mode, depth, flags, fault):
    wire=b"".join(struct.pack(">I",len(p))+p for p in packets)
    p=subprocess.run([exe,mode,str(depth),str(flags),str(fault)],input=wire,capture_output=True,check=True)
    return p.stdout,re.sub(rb" @ 0x[\da-fA-F]+\]",b"]",p.stderr)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock",type=Path,required=True)
    parser.add_argument("--samples",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--native",type=Path,default=PORT.parents[1]/"core/.lake/build/bin/nativeC")
    args=parser.parse_args()
    out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
    stock,checked=build(args.stock.resolve(),out,args.native.resolve())
    a=subprocess.run([stock,"dsp"],stdout=subprocess.PIPE,check=True)
    b=subprocess.run([checked,"dsp"],stdout=subprocess.PIPE,check=True)
    if a.stdout!=b.stdout:raise SystemExit("TAK stereo DSP byte discrepancy")
    print("four registered stereo functions, lengths 0..513, matched",len(a.stdout),"bytes",flush=True)
    rows=[]
    failed=[]
    def compare(name,packets,mode,depth,flags,fault,valid):
        a=observe(stock,packets,mode,depth,flags,fault)
        b=observe(checked,packets,mode,depth,flags,fault)
        good=a==b
        active=bool(a[0])
        if name.startswith("raw-") and flags==9 and not fault:
            # A retained AVFrame is emitted once more after avcodec_free_context.
            n,depth,ch=map(int,name.split("-")[1:])
            pcm=bytearray()
            for i in range(n):
                for j in range(ch):
                    sample=((i*257-j*91)^(i<<(depth-3))) & ((1<<depth)-1)
                    if depth==8:pcm.append((sample+128)&255)
                    elif depth==16:pcm.extend(sample.to_bytes(2,sys.byteorder))
                    else:pcm.extend((sample<<8).to_bytes(4,sys.byteorder))
            good=good and b[0]==pcm*2
        if valid and not active:good=False
        rows.append((name,mode,depth,flags,fault,active,len(a[0]),good))
        if not good:
            tag=f"{name}.{mode}.{depth}.{flags}.{fault}"
            for side,result in (("stock",a),("surface",b)):
                (out/(tag+"."+side+".log")).write_bytes(result[1])
                (out/(tag+"."+side+".pcm")).write_bytes(result[0])
            failed.append(tag)
    for name,depth,packets in corpus():
        good=not name.startswith(("invalid-","truncated-","payload-crc","header-crc","sync"))
        flags=(9,) if good else (0,1,9)
        for flag in flags:
            for mode in ("direct","public"):
                compare(name,packets,mode,depth,flag,0,good)
    for depth in (8,16,24):
        packets=[raw(14,depth,2),raw(12,depth,2)]
        for fault in ((1,2,5) if depth<24 else (1,2)):
            for mode in ("direct","public"): compare("allocator-retry",packets,mode,depth,9,fault,True)
        for fault in (3,4):
            audio,events=observe(checked,packets[:1],"direct",depth,9,fault)
            if audio or b"CALL -1094995529 0" not in events:failed.append(f"guarded-storage-{depth}-{fault}")
    media=args.samples/"lossless-audio/luckynight-partial.tak"
    for threads in (1,4):
        for errors in ("0","crccheck+explode"):
            options=["-v","error","-threads",str(threads),"-err_detect",errors,"-i",media,"-c:a","pcm_s16le","-f","s16le","pipe:1"]
            a=subprocess.run([args.stock/"ffmpeg",*options],capture_output=True,check=True)
            b=subprocess.run([out/"ffmpeg",*options],capture_output=True,check=True)
            good=bool(a.stdout) and a.stdout==b.stdout
            rows.append(("official-"+errors,"cli",16,threads,0,True,len(a.stdout),good))
            if not good:failed.append(f"official-{threads}-{errors}")
    (out/"results.json").write_text(json.dumps({"comparisons":rows,"failures":failed},indent=2)+"\n")
    print(f"{len(rows)-sum(not r[-1] for r in rows)}/{len(rows)} stock comparisons; {sum(r[5] for r in rows)} with decoded PCM",flush=True)
    if failed:raise SystemExit("discrepancies: "+", ".join(failed))
    print("6 short AVBufferRef and packet backing refusals, balanced AVFrame release",flush=True)


if __name__=="__main__":
    main()
