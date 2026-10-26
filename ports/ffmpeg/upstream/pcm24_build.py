"""Build pinned FFmpeg with stock or Vive-backed signed 24-bit big-endian PCM."""

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1]/"core"
sys.path.insert(0, str(HERE))
from build import prepare
sys.path.insert(0, str(PORT))
from fixtures import verify_reference
from reference import CACHE, configure_args

OUT = CACHE/"vive-pcm24-substitution"
ENTRIES = ("decode_s24be","encode_s24be")


def configured(binary):
    config = next(line for line in verify_reference(binary) if line.startswith("configuration: "))
    return shlex.split(config.removeprefix("configuration: "))


def library(link, compiler, cc):
    link.mkdir(exist_ok=True)
    objs = []
    for name in ENTRIES:
        c, obj = link/(name+".c"), link/(name+".o")
        with c.open("w") as stream:
            subprocess.run([compiler, "export", PORT/"pcm24.vive", name, "vive_"+name], stdout=stream, check=True)
        subprocess.run([cc, "-std=c11","-O3","-fPIC","-I",CORE/"runtime","-c",c,"-o",obj],check=True)
        objs.append(obj)
    subprocess.run(["ar","rcs",link/"libvive_pcm24.a",*objs],check=True)


def build(out, archive, mode, compiler, cc, jobs, reference):
    out.mkdir(parents=True,exist_ok=True)
    source, target = out/("src-"+mode), out/mode
    prepare(source,archive)
    target.mkdir(exist_ok=True)
    env = {**os.environ,"GIT_CEILING_DIRECTORIES":str(out)}
    stock = out/"stock/ffmpeg"
    if mode == "vive" and stock.is_file():
        flags = configured(stock)
    else:
        flags = configured(reference) if reference.is_file() else configure_args()
        # The upstream signed 24-bit MOV codec/seek tests also generate S16 WAV.
        flags += ["--enable-demuxer=mov,wav,pcm_s16le", "--enable-muxer=mov,wav,pcm_s16le",
                  "--enable-encoder=pcm_s16le", "--enable-decoder=pcm_s16le", f"--cc={cc}"]
    if mode == "vive":
        link = out/"link"
        library(link,compiler,cc)
        patch = HERE/"pcm24.patch"
        if subprocess.run(["git","apply","--reverse","--check",patch],cwd=source,env=env,
                          capture_output=True).returncode:
            subprocess.run(["git","apply",patch],cwd=source,env=env,check=True)
        (source/"libavcodec/pcm.c").touch()
        flags += ["--enable-version3","--enable-libvive-pcm24",f"--extra-cflags=-I{HERE}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([source/"configure",*flags],cwd=target,env=env,check=True)
    subprocess.run(["make",f"-j{jobs}","ffmpeg","ffprobe"],cwd=target,env=env,check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--archive",type=Path,default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--mode",choices=("stock","vive","both"),default="both")
    p.add_argument("--reference",type=Path,default=CACHE/"reference-pcm/ffmpeg")
    p.add_argument("--native-c",type=Path,default=CORE/".lake/build/bin/nativeC")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("-j",type=int,default=min(os.cpu_count() or 1,8))
    args = p.parse_args()
    for name in (("stock","vive") if args.mode=="both" else (args.mode,)):
        print(build(args.out.resolve(),args.archive.resolve(),name,args.native_c.resolve(),
                    args.cc,args.j,args.reference.resolve()))
