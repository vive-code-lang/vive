"""Build AVC frame presentation and display order."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

CALLERS = {"presentation.vive": ("avc_frame_properties",), "reorder.vive": ("avc_frame_select",)}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, flags=(), local=False):
    groups = dict(CALLERS)
    groups["presentation.vive"] = ("avc_frame_display", "avc_frame_properties")
    return annexb_build.library(HERE, out, core, native, cc, flags, local, groups,
                                "vive_avc_output.h", "VIVE_AVC_OUTPUT_LOCAL")


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_slice", groups=CALLERS, version3=False)
