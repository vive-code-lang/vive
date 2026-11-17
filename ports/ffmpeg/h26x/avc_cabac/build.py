"""Build the Surface AVC CABAC workers in the pinned FFmpeg decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"initial.vive": ("avc_cabac_init",),
          "syntax.vive": tuple("avc_cabac_" + field for field in
                               ("field", "intra_type", "skip", "intra4", "chroma_mode", "luma_pattern",
                                "chroma_pattern", "p_sub", "b_sub", "ref", "mvd"))}
GROUPS.update({"residual.vive": ("avc_cabac_residual",),
               "residual_luma.vive": ("avc_cabac_luma_residual",)})
HEADERS = ("../cabac_cursor.h", "avc_cabac_input.h", "avc_cabac_residual.h",
           "avc_cabac_residual_adapter.h", "avc_cabac_residual_luma.h", "avc_cabac_residual_luma_adapter.h")
FLAGS = ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "avc_cabac.h", "VIVE_AVC_CABAC_LOCAL", extra_headers=tuple(HERE / name for name in HEADERS))


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_cabac", groups=GROUPS,
                            version3=False)
