"""Build pinned stock and optional checked Layer III FFmpeg executables."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT))
from ports.ffmpeg.upstream.build import CACHE, prepare
from ports.ffmpeg.mpaudio.float.build import append as add_float_dsp

OUT = CACHE/"mpaudio-registered/full-fixed"
EXPORTS = {"mpa_header":"frame", "mp3_side_info":"side_info",
           "mp3_reorder":"spectral", "mp3_antialias_fixed":"spectral",
           "mp3_scalefactor_bits":"scalefactors", "mp3_scalefactors":"scalefactors", "mp3_huff_try":"huffman_try",
           "mp3_exponents":"exponents", "mp3_requant_fixed":"requant",
           "mp3_stereo_fixed":"stereo", "mp3_imdct_fixed":"imdct",
           "mp3_synth_fixed":"synthesis"}


def library(out, native, cc, runtime=None):
    runtime = runtime or ROOT/"core/runtime"
    inc = out/"include"
    inc.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE/"adapter_vive.h", inc/"vive_mpaudio.h")
    shutil.copyfile(HERE/"adapter.h", inc/"vive_mpaudio_adapter.h")
    objects = []
    for name, module in EXPORTS.items():
        source, obj = out/(name+".c"), out/(name+".o")
        with source.open("w") as dest:
            subprocess.run([native, "export", HERE/(module+".vive"), name, "vive_"+name],
                           cwd=ROOT/"core", stdout=dest, check=True)
        subprocess.run([cc,"-std=c11","-O3","-fPIC","-I",runtime,"-include",inc/"vive_mpaudio.h",
                        "-c",source,"-o",obj],check=True)
        objects.append(obj)
    subprocess.run(["ar","rcs",out/"libvive_mpaudio.a",*objects],check=True)


def build(out, mode, native, cc, archive, jobs, float_core=None, runtime=None):
    out.mkdir(parents=True,exist_ok=True)
    src, target = out/("src-"+mode), out/mode
    if src.is_symlink() or target.is_symlink():
        raise ValueError(f"Choose an isolated output directory for {mode}")
    prepare(src,archive)
    target.mkdir(exist_ok=True)
    flags = ["--disable-everything","--disable-autodetect","--disable-doc","--disable-debug","--disable-ffplay",
             "--enable-ffmpeg","--enable-ffprobe","--enable-protocol=file,pipe","--enable-demuxer=mp3,wav,pcm_s16le,pcm_f32le",
             "--enable-muxer=pcm_s16le,pcm_f32le","--enable-decoder=mp3,mp3float,pcm_s16le,pcm_f32le",
             "--enable-encoder=pcm_s16le,pcm_f32le","--enable-parser=mpegaudio","--enable-filter=atrim,aresample,aformat,anull",
             "--cc="+cc]
    env = os.environ | {"GIT_CEILING_DIRECTORIES":str(out)}
    if mode == "vive":
        link = out/"link"
        library(link,native,cc,runtime)
        patch = HERE/"registered.patch"
        float_patch = HERE/"float/registered.patch"
        def applied(path):
            return subprocess.run(["git","apply","--reverse","--check",path],cwd=src,env=env,capture_output=True).returncode == 0
        if applied(float_patch):
            if not float_core:
                raise ValueError("use a separate build directory for the fixed profile")
        else:
            if not applied(patch):
                subprocess.run(["git","apply",patch],cwd=src,env=env,check=True)
            if float_core:
                subprocess.run(["git","apply",float_patch],cwd=src,env=env,check=True)
        if float_core:
            add_float_dsp(link,float_core,cc)
        (src/"libavcodec/mpegaudiodec_template.c").touch()
        flags += ["--enable-version3","--enable-libvive-mpaudio",f"--extra-cflags=-I{link/'include'}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src/"configure",*flags],cwd=target,env=env,check=True)
    subprocess.run(["make",f"-j{jobs}","ffmpeg","ffprobe"],cwd=target,env=env,check=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--archive",type=Path,default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--runtime",type=Path,help="runtime headers for the fixed-point compiler")
    p.add_argument("--mode",choices=("stock","vive","both"),default="both")
    p.add_argument("--float-core",type=Path, help="Core with ordinary binary32 support for the qualified x86-64 DSP profile")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("-j",type=int,default=8)
    args=p.parse_args()
    for mode in (("stock","vive") if args.mode=="both" else (args.mode,)):
        build(args.out.resolve(),mode,args.native_c.resolve(),args.cc,args.archive.resolve(),args.j,
              args.float_core.resolve() if args.float_core else None,
              args.runtime.resolve() if args.runtime else None)
