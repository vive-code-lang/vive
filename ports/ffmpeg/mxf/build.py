"""Build an MXF feature into the pinned FFmpeg tools and inspect its registered caller."""
from pathlib import Path
import subprocess
import sys

FF = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FF))
from bsf import annexb_build
from avutil.local_exports import NativeLibrary

FLAGS = ("--enable-demuxer=mxf,mov,dv,rawvideo,wav,mpegvideo,ffmetadata",
         "--enable-muxer=mxf,mxf_d10,mxf_opatom,nut,framecrc,framemd5,crc,ffmetadata,rawvideo",
         "--enable-decoder=mpeg2video,prores,rawvideo,pcm_s16le,pcm_s24le,pcm_s32le,dvvideo,h264,jpeg2000",
         "--enable-encoder=mpeg2video,pcm_s16le,pcm_s24le,pcm_s32le,dvvideo",
         "--enable-parser=mpegvideo,h264,dca,dvvideo", "--enable-filter=scale,format,aresample")

def library(here, roots, name, out, core, native, cc, flags=(), local=False):
    groups = tuple((here / file, tuple(names), (here / file,)) for file, names in roots.items())
    package = NativeLibrary(here, name + ".h", name + "_adapter.h", "VIVE_" + name.upper() + "_LOCAL",
                            "libvive_" + name + ".a", groups)
    return package.build(out, core, native, cc, local_exports=local, flags=flags)


def run(here, desc, name, root_groups, lib, caller):
    args = annexb_build.options(here, desc)
    annexb_build.registered(args, here, FLAGS, lib, version3=False, feature=name.replace("_", "-"))
    if args.mode == "vive":
        obj = args.out / "vive/libavformat" / (caller + ".o")
        symbols = {ln.split()[-1].lstrip("_") for ln in subprocess.check_output(["nm", "-u", obj], text=True).splitlines() if ln.split()}
        roots = {"vive_" + n for group in root_groups.values() for n in group}
        if (symbols & roots) != (set() if args.local_exports else roots):
            raise ValueError(f"{obj} unresolved checked functions {symbols & roots}")
