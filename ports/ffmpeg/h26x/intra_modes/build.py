"""Build registered H.264 intra prediction mode selection."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"modes.vive": ("avc_intra4_modes", "avc_intra_mode")}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264,svq3", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "vive_intra_modes.h", "VIVE_INTRA_MODES_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, (*FLAGS, "--enable-zlib"), library, unit="h264_parse", groups=ROOTS,
                            version3=False)
