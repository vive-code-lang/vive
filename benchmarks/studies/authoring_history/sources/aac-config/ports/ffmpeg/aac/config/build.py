"""Build the checked ISO MPEG-4 audio config reader into FFmpeg's codec archive."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0,str(PORT))
from upstream.avclient import client_link
from avutil.rational.build import recipe

SAN = ("-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer")
CONTROLS = {
    "offset": ("  sub specific saved start", "  sub specific saved start\n  sub specific specific 1"),
    "extension": ("  eq mark 0x2b7 -> object next", "  eq mark 0x2b8 -> object next"),
    "draft": ("  call m4a_sbr data pos cap object found ?",
              "  call m4a_sbr data pos cap object found ?\n  select.eq found object 29 1 found"),
    "als": ("  set channels als_channels", "  sub channels als_channels 1"),
}


def library(out, native, cc, runtime=None, flags=(), control=None):
    out.mkdir(parents=True,exist_ok=True)
    for name in ("vive_m4a.h","m4a_vive.h"):
        shutil.copyfile(HERE/name,out/name)
    source=HERE/"config.vive"
    if control:
        loc=out/"changed/ports/ffmpeg/aac/config"
        loc.mkdir(parents=True,exist_ok=True)
        for n in ("config_bits.vive","rates.vive"):
            shutil.copyfile(HERE.parent/n,loc.parent/n)
        for target,donor in ((loc.parents[1]/"bsf",PORT/"bsf"),(loc.parents[3]/"core",PORT.parents[1]/"core")):
            if not target.exists():target.symlink_to(donor)
        old,new=CONTROLS[control]
        text=source.read_text()
        if text.count(old)!=1:raise ValueError("missing source control")
        source=loc/"config.vive"
        source.write_text(text.replace(old,new))
    runtime=runtime or native.resolve().parents[3]/"runtime"
    subprocess.run([native,"export-many",source,out,"m4a_config","vive_m4a_config"],check=True)
    obj=out/"m4a_config.o"
    subprocess.run([cc,"-std=c11","-O2","-fPIC","-I",runtime,*flags,"-c",out/"vive_m4a_config.c","-o",obj],check=True)
    archive=out/"libvive_m4audio.a"
    subprocess.run(["ar","rcs",archive,obj],check=True)
    return archive


def compile_unit(stock, src, unit, source, out, flags=()):
    rel=unit+".o"
    cmd=recipe(stock,"src/"+unit+".c",rel," -o "+rel+" ")
    for i,a in enumerate(cmd):
        if a.endswith("/"+unit+".c"):cmd[i]=source
        elif a.endswith("/"+unit+".d"):cmd[i]=out.with_suffix(".d")
    cmd[cmd.index("-o")+1]=out
    cmd[1:1]=["-I",out.parent,"-I",src/Path(unit).parent]
    subprocess.run([*cmd,*flags],cwd=stock,check=True)


def observed_object(stock, out):
    src=(stock/"src").resolve()
    d=out/"observe";d.mkdir(parents=True,exist_ok=True)
    unit="libavcodec/aac/aacdec"
    text=(src/(unit+".c")).read_text()
    marker="static int decode_audio_specific_config(AACDecContext *ac,"
    if text.count(marker)!=1:raise ValueError("pinned AAC config entry not found")
    source=d/"aacdec.c"
    source.write_text(text.replace(marker,(HERE/"observe.h").read_text()+"\n"+marker))
    obj=d/"aacdec.o"
    compile_unit(stock,src,unit,source,obj)
    return obj


def link_observer(stock, archive, observer, output, extra=(), cc=None):
    src=(stock/"src").resolve()
    observed=observer.parent/(output.name+".a")
    shutil.copyfile(archive,observed)
    subprocess.run(["ar","rcs",observed,observer],check=True)
    link=client_link(stock)
    link=[arg for arg in link if arg!="-Qunused-arguments"]
    link[1:1]=["-I",stock,"-I",src,HERE/"api.c"]
    if cc:link[0]=cc
    link[link.index("-o")+1]=output
    link[link.index("-lavcodec")]=observed
    subprocess.run([*link,*extra],cwd=stock,check=True)


def relink(stock, out, native, cc, sanitize=False, control=None):
    flags=SAN if sanitize else ()
    lib=library(out,native,cc,flags=flags,control=control)
    src=(stock/"src").resolve()
    codec=out/"libavcodec";codec.mkdir(exist_ok=True)
    unit="libavcodec/mpeg4audio"
    orig=src/(unit+".c");target=out/(unit+".c")
    shutil.copyfile(orig,target)
    subprocess.run(["git","apply","--include="+unit+".c",HERE/"ffmpeg.patch"],cwd=out,
                   env={**os.environ,"GIT_CEILING_DIRECTORIES":str(out)},check=True)
    (out/"config.h").write_text((stock/"config.h").read_text()+"\n#define CONFIG_LIBVIVE_M4AUDIO 1\n")
    obj=out/"mpeg4audio.o"
    compile_unit(stock,src,unit,target,obj,flags)
    replacement=out/"libavcodec.a"
    shutil.copyfile(stock/"libavcodec/libavcodec.a",replacement)
    subprocess.run(["ar","rcs",replacement,obj],check=True)

    # Only these API clients expose the nested native AAC caller and its
    # rollback. Normal ffmpeg and ffprobe keep the production AAC object.
    observer=observed_object(stock,out)
    link_observer(stock,stock/"libavcodec/libavcodec.a",observer,out/"api-stock")
    link_observer(stock,replacement,observer,out/"api",[lib,*flags],cc)
    for name in ("ffmpeg","ffprobe"):
        link=recipe(stock,"libavformat/libavformat.a",name+"_g"," -o "+name+"_g ")
        link=[arg for arg in link if arg!="-Qunused-arguments"]
        link[0]=cc;link[link.index("-o")+1]=out/name;link[link.index("-lavcodec")]=replacement
        subprocess.run([*link,lib,*flags],cwd=stock,check=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--native-c",type=Path)
    p.add_argument("--observed-build",type=Path)
    p.add_argument("--stock-build",type=Path)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--control",choices=CONTROLS)
    args=p.parse_args()
    if args.observed_build:
        build=args.observed_build.resolve();out=args.out.resolve()
        link_observer(build,build/"libavcodec/libavcodec.a",observed_object(build,out),out/"api")
    elif not args.native_c:
        p.error("--native-c is required to build a checked provider")
    elif args.stock_build:
        relink(args.stock_build.resolve(),args.out.resolve(),args.native_c,args.cc,args.sanitize,args.control)
    else:
        library(args.out.resolve(),args.native_c,args.cc,flags=SAN if args.sanitize else (),control=args.control)
