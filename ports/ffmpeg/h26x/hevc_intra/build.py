"""Build FFmpeg with the checked HEVC intra predictor."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"layout.vive": ("hevc_intra_format", "hevc_intra_frame_window", "hevc_intra_pixel_window"),
         "pixels.vive": ("hevc_intra_predict",), "intra.vive": ("hevc_intra",)}
FLAGS = ("--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-parser=hevc", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "hevc_intra.h", "VIVE_HEVC_INTRA_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/pred", groups=ROOTS, version3=False)
