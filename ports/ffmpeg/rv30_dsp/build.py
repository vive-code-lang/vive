"""Build real RV30 decoding with checked luma and its shared H.264 chroma provider."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"thirdpel.vive": ("rv30_luma",)}
FLAGS = ("--enable-decoder=rv30", "--enable-parser=rv34", "--enable-demuxer=rm",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv30_dsp.h", "VIVE_RV30_DSP_LOCAL")


def shared_chroma(args):
    from h264_mc_chroma import native_build as chroma
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source, link = out / "src-vive", out / "link"
    annexb_build.prepare(source, args.archive.resolve())
    patch = chroma.HERE / "register.patch"
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=source, env=env,
                      capture_output=True).returncode:
        subprocess.run(["git", "apply", patch], cwd=source, env=env, check=True)
    core = args.core.resolve()
    chroma.library(link, args.native or core / ".lake/build/bin/nativeC", args.cc, core / "runtime")
    for name in ("h264_mc_chroma.h", "h264_mc_chroma_adapter.h"):
        shutil.copyfile(chroma.HERE / name, link / name)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    flags = FLAGS
    if args.mode == "vive":
        shared_chroma(args)
        flags += ("--enable-libvive-h264-mc-chroma",)
    annexb_build.registered(args, HERE, flags, library, unit="rv30dsp", groups=ROOTS)
    if args.mode == "vive":
        annexb_build.check_registered_exports(args.out / "vive", "h264chroma",
                                             {"chroma.vive": ("h264_mc_chroma", "h264_mc_chroma_shared")}, False)
