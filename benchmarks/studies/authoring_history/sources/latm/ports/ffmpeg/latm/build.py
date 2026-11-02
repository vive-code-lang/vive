"""Build the registered LATM muxer and its direct AVFormatContext comparison."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link
from avutil.rational.build import recipe

ENTRIES = ("latm_config", "latm_input", "latm_filter", "latm_frame")
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
CONTROLS = {
    "config": ("  set value 0x2000", "  set value 0x2001"),
    "length": ("  set value 255", "  set value 254"),
    "dse": ("  and value value 0xfe", "  and value value 0xff"),
}


def library(out, native, cc, runtime=None, flags=(), source=None):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("latm_vive.h", "vive_latm.h"):
        shutil.copyfile(HERE/name, out/name)
    source = (source or HERE/"mux.vive").resolve()
    runtime = runtime or native.resolve().parents[3]/"runtime"
    exports = [x for name in ENTRIES for x in (name, "vive_" + name)]
    subprocess.run([native, "export-many", source, out, *exports], check=True)
    objects = []
    for name in ENTRIES:
        obj = out/(name+".o")
        subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-I", runtime, *flags,
                        "-c", out/("vive_"+name+".c"), "-o", obj], check=True)
        objects.append(obj)
    archive = out/"libvive_latm.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def relink(stock, out, native, cc, sanitize=False, control=None, raw=None):
    stock, out = stock.resolve(), out.resolve()
    flags = SAN if sanitize else []
    source = HERE/"mux.vive"
    if control:
        d = out/"control/ports/ffmpeg/latm"
        d.mkdir(parents=True, exist_ok=True)
        for name in ("aac","bsf"):
            path = d.parent/name
            if not path.exists(): path.symlink_to(HERE.parent/name)
        core = d.parents[2]/"core"
        if not core.exists(): core.symlink_to(HERE.parents[2]/"core")
        old, new = CONTROLS[control]
        text = source.read_text()
        if text.count(old) != 1: raise ValueError("source control not found")
        source = d/"mux.vive"
        source.write_text(text.replace(old,new))
    library_file = library(out,native,cc,flags=flags,source=source)
    src = (stock/"src").resolve()
    overlay = out/"src"
    rel = Path("libavformat/latmenc.c")
    changed = overlay/rel
    changed.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src/rel,changed)
    subprocess.run(["git","apply","--include="+str(rel),HERE/"ffmpeg.patch"],cwd=overlay,
                   env={**os.environ,"GIT_CEILING_DIRECTORIES":str(out)},check=True)
    (out/"config.h").write_text((stock/"config.h").read_text()+"\n#define CONFIG_LIBVIVE_LATM 1\n")
    obj=out/"latmenc.o"
    cmd=recipe(stock,"src/"+str(rel),"libavformat/latmenc.o"," -o libavformat/latmenc.o ")
    for i,arg in enumerate(cmd):
        if arg.endswith("/latmenc.c"):cmd[i]=changed
        elif arg.endswith("/latmenc.d"):cmd[i]=out/"latmenc.d"
    cmd[cmd.index("-o")+1]=obj
    cmd[1:1]=["-I",out,"-I",src/"libavformat"]
    subprocess.run([*cmd,*flags],cwd=stock,check=True)
    fmt=out/"libavformat.a"
    shutil.copyfile(raw/"libavformat.a" if raw else stock/"libavformat/libavformat.a",fmt)
    subprocess.run(["ar","rcs",fmt,obj],check=True)
    for name in ("ffmpeg","ffprobe","api"):
        if name == "api":
            link=client_link(stock)
            link[1:1]=["-I",stock,"-I",src,HERE/"api.c"]
            baseline=list(link)
            baseline[baseline.index("-o")+1]=out/"api-stock"
            subprocess.run(baseline,cwd=stock,check=True)
        else:
            link=recipe(stock,"libavformat/libavformat.a",name+"_g"," -o "+name+"_g ")
        link=[arg for arg in link if arg!="-Qunused-arguments"]
        link[0]=cc
        link[link.index("-o")+1]=out/name
        link[link.index("-lavformat")]=fmt
        archives=[library_file]
        if raw:archives.append(raw/"libvive_rawenc.a")
        subprocess.run([*link,*archives,*flags],cwd=stock,check=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--native-c",type=Path,required=True)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--stock-build",type=Path)
    p.add_argument("--raw-build",type=Path)
    p.add_argument("--control",choices=CONTROLS)
    a=p.parse_args()
    if a.stock_build:
        relink(a.stock_build,a.out,a.native_c,a.cc,a.sanitize,a.control,a.raw_build)
    else:
        library(a.out.resolve(),a.native_c,a.cc,flags=SAN if a.sanitize else ())
