"""Build the AVC slice coefficient scans and implicit weights."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

CALLERS = {"scans.vive": ("avc_slice_scan",), "implicit.vive": ("avc_slice_implicit",)}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, flags=(), local=False):
    return annexb_build.library(HERE, out, core, native, cc, flags, local, CALLERS,
                                "vive_avc_slice_setup.h", "VIVE_AVC_SLICE_SETUP_LOCAL")


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_slice", groups=CALLERS, version3=False)
