"""Build FFmpeg's H.264 picture references, concealment views and field completion."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"picture.vive": ("avc_picture_view", "avc_picture_unref", "avc_picture_ref", "avc_picture_field_end")}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "vive_avc_picture.h", "VIVE_AVC_PICTURE_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="h264_picture", groups=ROOTS, version3=False)
