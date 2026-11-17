"""Build AVC macroblock reconstruction in the original FFmpeg software decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from h26x.avc_direct.build import FLAGS

GROUPS = {"border.vive": ("avc_mb_border", "avc_mb_exchange"),
          "luma.vive": ("avc_mb_predict", "avc_mb_inverse"),
          "frame.vive": ("avc_mb_reconstruct", "avc_mb_pcm_row"),
          "motion.vive": ("avc_mb_motion",)}


def library(out, core, native, cc, flags=(), local=False):
    headers = [HERE / "avc_mb_border.h", HERE / "avc_mb_luma.h", HERE / "avc_mb_frame.h", HERE / "avc_mb_motion.h"]
    return annexb_build.library(HERE, out, core, native, cc, flags, local, GROUPS,
                                "vive_avc_mb.h", "VIVE_AVC_MB_LOCAL", extra_headers=headers)


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_mb", groups=GROUPS, version3=False)
