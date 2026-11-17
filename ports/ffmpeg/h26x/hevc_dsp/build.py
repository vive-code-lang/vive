"""Install the checked HEVC DSP callbacks on FFmpeg’s software decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {
    "transform.vive": ("hevc_inverse_transform", "hevc_inverse_dc", "hevc_dequant",
                       "hevc_rdpcm", "hevc_add_residual", "hevc_pcm"),
    "../../avutil/plane_window.vive": ("ff_plane_window",),
    "../hevc_mc/motion.vive": ("hevc_motion_windows", "hevc_motion_block", "hevc_compose"),
    "../hevc_filter/sao.vive": ("hevc_sao_band", "hevc_sao_edge", "hevc_sao_restore"),
    "../hevc_filter/deblock.vive": ("hevc_deblock",),
}
EXTRA_HEADERS = tuple(HERE.parent / path for path in (
    "hevc_mc/hevc_mc.h", "hevc_mc/hevc_mc_adapter.h", "hevc_filter/hevc_filter.h",
    "hevc_filter/sao_callbacks.h", "hevc_filter/sao_adapter.h", "hevc_filter/deblock_adapter.h",
))
FLAGS = ("--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-parser=hevc", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, (*cflags, "-I" + str(out)), local_exports,
                                ROOTS, "hevc_dsp.h", "VIVE_HEVC_DSP_LOCAL", extra_headers=EXTRA_HEADERS)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/dsp", groups=ROOTS, version3=False)
