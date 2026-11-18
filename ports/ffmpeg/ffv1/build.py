"""Build pinned stock and checked FFmpeg FFV1 codecs."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"upstream"))
from build import CACHE, REPO, prepare

OUT = CACHE/"ffv1-rice"
FLAGS = ["--disable-everything","--disable-autodetect","--disable-doc","--disable-debug","--disable-ffplay",
         "--enable-ffmpeg","--enable-ffprobe","--enable-protocol=file,pipe","--enable-demuxer=rawvideo,avi,matroska",
         "--enable-muxer=rawvideo,avi,matroska,framecrc,framemd5","--enable-decoder=ffv1,rawvideo,pgmyuv",
         "--enable-encoder=ffv1,rawvideo","--enable-parser=ffv1","--enable-filter=scale,format,null"]


def library(link,native,cc,runtime=None):
    link.mkdir(exist_ok=True)
    runtime=runtime or REPO/"core/runtime"
    for header in ("allocation.h","vive_core.h"):
        shutil.copyfile(runtime/header,link/header)
    objects=[]
    for name in ("ffv1_rice_put","ffv1_rice_get","ffv1_packet_rice_get"):
        c,obj=link/(name+".c"),link/(name+".o")
        with c.open("w") as out:
            subprocess.run([native,"export",HERE/"rice.vive",name,"vive_"+name],stdout=out,check=True)
        subprocess.run([cc,"-O3","-fPIC","-std=c11","-include",HERE/"ffv1_rice_vive.h",
                        "-c",c,"-o",obj],check=True)
        objects.append(obj)
    subprocess.run(["ar","rcs",link/"libvive_ffv1_rice.a",*objects],check=True)


def build(out,archive,mode,native,cc,jobs,runtime):
    out.mkdir(parents=True,exist_ok=True)
    src,target,link=out/("src-"+mode),out/mode,out/"link"
    prepare(src,archive)
    target.mkdir(exist_ok=True)
    flags=[*FLAGS,"--cc="+cc]
    env={**os.environ,"GIT_CEILING_DIRECTORIES":str(out)}
    if mode=="vive":
        library(link,native,cc,runtime)
        patch=HERE/"ffv1_rice.patch"
        if subprocess.run(["git","apply","--reverse","--check",patch],cwd=src,env=env,capture_output=True).returncode:
            subprocess.run(["git","apply",patch],cwd=src,env=env,check=True)
        for name in ("ffv1enc.c","ffv1dec.c"):
            (src/"libavcodec"/name).touch()
        flags+=["--enable-version3","--enable-libvive-ffv1-rice","--extra-cflags=-I"+str(HERE),"--extra-ldflags=-L"+str(link)]
    subprocess.run([src/"configure",*flags],cwd=target,env=env,check=True)
    subprocess.run(["make",f"-j{jobs}","ffmpeg","ffprobe"],cwd=target,env=env,check=True)
    return target


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--archive",type=Path,default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--mode",choices=("stock","vive","both"),default="both")
    p.add_argument("--native-c",type=Path,default=REPO/"core/.lake/build/bin/nativeC")
    p.add_argument("--runtime",type=Path,default=REPO/"core/runtime")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("-j",type=int,default=6)
    a=p.parse_args()
    for m in (("stock","vive") if a.mode=="both" else [a.mode]):
        print(build(a.out.resolve(),a.archive.resolve(),m,a.native_c.resolve(),a.cc,a.j,a.runtime.resolve()))
