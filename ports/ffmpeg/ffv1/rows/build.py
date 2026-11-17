"""Build the checked FFV1 row library, standalone gray profile, and optional registered codecs."""
import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE.parent/"upstream"))
from build import CACHE,PIN,REPO,prepare

spec=importlib.util.spec_from_file_location("ffv1_rice_builder",BASE/"build.py")
rice=importlib.util.module_from_spec(spec)
spec.loader.exec_module(rice)
OUT=CACHE/"ffv1-rows-builtin"
EXPORTS={"lines":("ffv1_line_put","ffv1_line_get","ffv1_packet_line_get"),
         "range":("ffv1_range_predict","ffv1_range_difference","ffv1_range_restore"),
         "footer":("ffv1_slice_count","ffv1_slice_crc","ffv1_slice_tail","ffv1_slice_seal",
                   "ffv1_packet_slice_count","ffv1_packet_slice")}
GRAY=("ffv1_gray_encode","ffv1_gray_decode","ffv1_gray_kind")


def generate(link,native,cc,runtime,groups,header=None):
    link.mkdir(parents=True,exist_ok=True)
    for h in ("vive_core.h","allocation.h"):
        shutil.copyfile(runtime/h,link/h)
    objects=[]
    for source,exports in groups.items():
        for name in exports:
            c,obj=link/(name+".c"),link/(name+".o")
            with c.open("w") as out:
                subprocess.run([native,"export",HERE/(source+".vive"),name,"vive_"+name],stdout=out,check=True)
            flags=["-include",header] if header else []
            subprocess.run([cc,"-O3","-fPIC","-std=c11",*flags,"-c",c,"-o",obj],check=True)
            objects.append(obj)
    return objects


def library(link,native,cc,runtime=None):
    objects=generate(link,native,cc,runtime or REPO/"core/runtime",EXPORTS,HERE/"ffv1_rows_vive.h")
    subprocess.run(["ar","rcs",link/"libvive_ffv1_rows.a",*objects],check=True)


def standalone(link,native,cc,runtime):
    objects=generate(link,native,cc,runtime,{"gray":GRAY})
    subprocess.run([cc,"-shared",*objects,"-o",link/"ffv1gray.so"],check=True)


def registered(out,archive,mode,native,cc,runtime,jobs):
    src=out/("src-"+mode); target=out/mode; link=out/"link"
    prepare(src,archive)
    target.mkdir(exist_ok=True)
    flags=[*rice.FLAGS,"--cc="+cc]
    env={**os.environ,"GIT_CEILING_DIRECTORIES":str(out)}
    if mode=="vive":
        rice.library(link,native,cc,runtime)
        library(link,native,cc,runtime)
        rows=HERE/"ffv1_rows.patch"
        def applied(patch):
            return subprocess.run(["git","apply","--reverse","--check",patch],cwd=src,env=env,capture_output=True).returncode==0
        if not applied(rows):
            base=BASE/"ffv1_rice.patch"
            if not applied(base):subprocess.run(["git","apply",base],cwd=src,env=env,check=True)
            subprocess.run(["git","apply",rows],cwd=src,env=env,check=True)
        for name in ("ffv1enc.c","ffv1dec.c"):
            (src/"libavcodec"/name).touch()
        flags+=["--enable-version3","--enable-libvive-ffv1-rice","--enable-libvive-ffv1-rows",
                "--extra-cflags=-I"+str(BASE)+" -I"+str(HERE),"--extra-ldflags=-L"+str(link)]
    subprocess.run([src/"configure",*flags],cwd=target,env=env,check=True)
    subprocess.run(["make",f"-j{jobs}","ffmpeg","ffprobe"],cwd=target,check=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--archive",type=Path,default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--native-c",type=Path,default=REPO/"core/.lake/build/bin/nativeC")
    p.add_argument("--runtime",type=Path,default=REPO/"core/runtime")
    p.add_argument("--mode",choices=("stock","vive","standalone","all"),default="all")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("-j",type=int,default=4)
    args=p.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    native,runtime=args.native_c.resolve(),args.runtime.resolve()
    for mode in (("standalone","stock","vive") if args.mode=="all" else [args.mode]):
        if mode=="standalone":standalone(out/"link",native,args.cc,runtime)
        else:registered(out,args.archive.resolve(),mode,native,args.cc,runtime,args.j)


if __name__=="__main__":main()
