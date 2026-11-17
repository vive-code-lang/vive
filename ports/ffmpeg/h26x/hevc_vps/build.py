"""Build the Surface video parameter set parsers registered in libavcodec."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

PARAMETERS = ("hevc_ptl", "hevc_hrd")
VPS = ("hevc_decode_vps", "hevc_vps_equal")
ROOTS = (*PARAMETERS, *VPS)
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_vps.h", "ptl_hrd_adapter.h", "vps_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    source = HERE / "parameters.vive"
    vps = HERE / "vps.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_vps.h", "libvive_hevc_vps.a",
                           [(source, PARAMETERS, (source,)), (vps, VPS, (vps,))], flags)


if __name__ == "__main__":
    def build(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build, version3=False)
