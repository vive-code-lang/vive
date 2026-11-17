"""Build the registered RealVideo 3 and 4 parser."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"picture.vive": ("rv34_picture",)}
FLAGS = ("--enable-decoder=rv30,rv40", "--enable-parser=rv34", "--enable-demuxer=rm",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv34_parser.h", "VIVE_RV34_PARSER_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv34_parser", groups=ROOTS, version3=False)
