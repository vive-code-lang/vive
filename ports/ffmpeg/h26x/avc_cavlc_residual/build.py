"""Build the registered H.264 CAVLC residual scheduler."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"residual.vive": ("avc_cavlc_residual",)}
FLAGS = ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=rawvideo,framecrc,framemd5")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vive_cavlc_residual.h", "VIVE_AVC_CAVLC_RESIDUAL_LOCAL",
                                extra_headers=(HERE.parent / "bit_context.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="h264_cavlc", groups=GROUPS,
                            version3=False)
