"""Build FFmpeg with checked inter-prediction geometry and edge emulation."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"inter.vive": ("hevc_inter_block",), "edge.vive": ("hevc_inter_edge",)}
FLAGS = ("--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-parser=hevc", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "hevc_inter_mc.h", "VIVE_HEVC_INTER_MC_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/hevcdec", groups=ROOTS, version3=False)
