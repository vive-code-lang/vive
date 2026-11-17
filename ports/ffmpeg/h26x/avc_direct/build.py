"""Build FFmpeg's H.264 direct-motion predictor for B slices."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

CALLERS = {"references.vive": ("avc_direct_distances", "avc_direct_lists"),
           "motion.vive": ("avc_direct_motion",)}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, flags=(), local=False):
    roots = dict(CALLERS)
    roots["references.vive"] = (*roots["references.vive"], "avc_direct_scale")
    return annexb_build.library(HERE, out, core, native, cc, flags, local, roots,
                                "vive_avc_direct.h", "VIVE_AVC_DIRECT_LOCAL")


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_direct", groups=CALLERS, version3=False)
