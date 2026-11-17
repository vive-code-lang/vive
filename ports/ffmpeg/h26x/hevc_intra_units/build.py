"""Build FFmpeg with checked HEVC intra prediction-unit signaling."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"units.vive": ("hevc_pu_modes",), "modes.vive": ("hevc_pu_default",)}
FLAGS = ("--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-parser=hevc", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "hevc_intra_units.h", "VIVE_HEVC_INTRA_UNITS_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/hevcdec", groups=ROOTS, version3=False)
