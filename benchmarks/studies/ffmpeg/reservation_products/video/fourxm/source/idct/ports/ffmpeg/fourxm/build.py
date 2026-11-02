"""Build the 4X Movie packet, output and block operations for its registered decoder."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

GROUPS = {"predict.vive": ("fourxm_predict", "fourxm_literal_pair", "fourxm_p_command", "fourxm_p_split"),
          "views.vive": ("fourxm_header", "fourxm_output_plane", "fourxm_p_streams"),
          "intra.vive": ("fourxm_intra_frame",),
          "motion.vive": ("fourxm_motion_table",),
          "idct.vive": ("fourxm_classic_idct",),
          "classic_rgb.vive": ("fourxm_rgb_block",),
          "p_code.vive": ("fourxm_p_code",),
          "fragment.vive": ("fourxm_fragment",)}
FLAGS = ["--enable-decoder=fourxm", "--enable-demuxer=fourxm", "--enable-muxer=framecrc,rawvideo"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                GROUPS, "fourxm_vive.h", "VIVE_FOURXM_LOCAL",
                                extra_headers=(HERE.parent / "avutil/decoder_planes.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="4xm", groups=GROUPS)
