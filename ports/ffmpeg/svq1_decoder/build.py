"""Build the registered Sorenson Video 1 video decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

FLAGS = ("--enable-decoder=svq1", "--enable-encoder=svq1", "--enable-demuxer=mov",
         "--enable-muxer=framecrc,framemd5,rawvideo,mov")
ROOTS = {"tables.vive": ("svq1_tables", "svq1_book"), "vector.vive": ("svq1_block",),
         "motion.vive": ("svq1_delta",), "header.vive": ("svq1_prefix", "svq1_rotate", "svq1_header"),
         "frame.vive": ("svq1_frame", "svq1_decode_start", "svq1_decode_end")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "svq1_decoder.h", "VIVE_SVQ1_DECODER_LOCAL", extra_headers=(HERE.parent / "bitstream/state.h",
                                HERE / "svq1_blocks_host.h", HERE / "svq1_frame_host.h"))


if __name__ == "__main__":
    a = annexb_build.options(HERE, __doc__)
    annexb_build.registered(a, HERE, FLAGS, library, unit="svq1dec", groups=ROOTS, version3=False)
