"""Build the checked entropy-to-coefficient path in FFmpeg's HEVC decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"residual.vive": ("hevc_residual_read",), "transform.vive": ("hevc_residual_transform",),
         "../hevc_quant/quant.vive": ("hevc_quant_plan", "hevc_quant_scatter"),
         "../hevc_cross/prediction.vive": ("hevc_cross_apply",)}
FLAGS = ("--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-parser=hevc", "--enable-muxer=framecrc,framemd5,rawvideo")
HEADERS = tuple(HERE.parent/directory/name for directory, names in (
    ("hevc_quant", ("vive_hevc_quant.h", "hevc_quant_adapter.h")),
    ("hevc_cross", ("vive_hevc_cross.h", "hevc_cross_adapter.h"))) for name in names)


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, (*cflags, "-I"+str(out)),
                                local_exports, ROOTS, "hevc_residual.h", "VIVE_HEVC_RESIDUAL_LOCAL",
                                extra_headers=HEADERS)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/cabac", groups=ROOTS, version3=False)
