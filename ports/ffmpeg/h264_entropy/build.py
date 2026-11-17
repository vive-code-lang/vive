"""Build the pinned registered FFmpeg CAVLC decoder with the checked Core exports."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from source_tree import checked_sources
sys.path.insert(0,str(HERE.parent/"upstream"))
from build import CACHE, REPO, prepare

FLAGS=["--disable-everything","--disable-autodetect","--disable-doc","--disable-debug","--disable-ffplay",
       "--disable-ffprobe","--enable-ffmpeg","--enable-protocol=file,pipe","--enable-decoder=h264","--enable-parser=h264",
       "--enable-demuxer=h264","--enable-muxer=rawvideo","--enable-encoder=rawvideo","--enable-filter=scale,format,null"]

def archive(native,runtime,cc,out):
    out.mkdir(parents=True,exist_ok=True)
    objects=[]
    with checked_sources(runtime,out) as port:
        for file,name in (("cavlc","h264_cavlc"),("scatter","h264_cavlc_apply"),
                          ("registered_block","h264_registered_coefficients")):
            c=out/(name+".c"); o=c.with_suffix(".o")
            with c.open("w") as dest:
                source = port / (file + ".vive")
                foreign = ["--trust-foreign-module", source] if file == "registered_block" else []
                subprocess.run([native,"export",source,name,"vive_"+name,*foreign],check=True,stdout=dest)
            subprocess.run([cc,"-std=c11","-O3","-fPIC","-I",runtime,"-c",c,"-o",o],check=True)
            objects.append(o)
    lib=out/"libvive_h264_cavlc.a"
    subprocess.run(["ar","rcs",lib,*objects],check=True)
    return lib

def registered(out,upstream,native,runtime,cc,jobs):
    out.mkdir(parents=True,exist_ok=True); src=out/"src"; target=out/"vive"
    prepare(src,upstream)
    patch=HERE/"ffmpeg.patch"; env={**os.environ,"GIT_CEILING_DIRECTORIES":str(out)}
    if subprocess.run(["git","apply","--reverse","--check",patch],cwd=src,env=env,capture_output=True).returncode:
        subprocess.run(["git","apply","--check",patch],cwd=src,env=env,check=True)
        subprocess.run(["git","apply",patch],cwd=src,env=env,check=True)
    lib=archive(native,runtime,cc,out/"link")
    target.mkdir(exist_ok=True)
    subprocess.run([src/"configure",*FLAGS,"--cc="+cc,"--enable-version3","--enable-libvive-h264-cavlc",
                    f"--extra-cflags=-I{HERE}",f"--extra-ldflags=-L{lib.parent}"],cwd=target,env=env,check=True)
    subprocess.run(["make",f"-j{jobs}","ffmpeg"],cwd=target,env=env,check=True)
    return target

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out",type=Path,default=CACHE/"h264-cavlc-registered")
    cli.add_argument("--archive",type=Path,default=CACHE/"n8.1.1.tar.gz")
    cli.add_argument("--native",type=Path,default=REPO/"core/.lake/build/bin/nativeC")
    cli.add_argument("--runtime",type=Path,default=REPO/"core/runtime")
    cli.add_argument("--cc",default=os.environ.get("CC","cc")); cli.add_argument("-j",type=int,default=4)
    a=cli.parse_args(); print(registered(a.out.resolve(),a.archive.resolve(),a.native.resolve(),a.runtime.resolve(),a.cc,a.j))
