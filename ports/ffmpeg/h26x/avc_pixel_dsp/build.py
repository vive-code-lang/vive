"""Build the H.264 deblocking and weighted prediction DSP callbacks."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"edge.vive": ("avc_deblock_edge",),
          "weight.vive": ("avc_weight_block", "avc_biweight_block")}
ROOTS = tuple(root for group in GROUPS.values() for root in group)
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=rawvideo,framecrc,framemd5")


def build_library(out, core, native, cc, flags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, flags, local_exports, GROUPS,
                                "vive_avc_pixel_dsp.h", "VIVE_AVC_PIXEL_DSP_LOCAL",
                                extra_headers=(HERE.parents[1] / "avutil/overlap_view.h", HERE / "avc_dsp_dispatch.h"))


def library(out, compiler, cc, runtime):
    return build_library(out, runtime.parent, compiler, cc)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, unit="h264dsp",
                            groups=GROUPS, version3=False)
