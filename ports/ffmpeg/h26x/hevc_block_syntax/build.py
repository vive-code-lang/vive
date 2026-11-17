"""Bind HEVC SAO syntax and PCM coding blocks to their registered decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"sao.vive": ("hevc_sao_params",),
         "pcm.vive": ("hevc_pcm_block", "hevc_mark_bypass", "hevc_mark_span")}
FLAGS = ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-muxer=framecrc,framemd5")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "hevc_block_syntax.h", "VIVE_HEVC_BLOCK_SYNTAX_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/hevcdec", groups=ROOTS, version3=False)
