"""Build FFmpeg with Surface decoded-picture output and metadata."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"hash.vive": ("hevc_hash_plane", "hevc_hash_message", "hevc_verify_picture"),
         "output.vive": ("hevc_finish_picture", "hevc_output_metadata")}
FLAGS = ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-muxer=framecrc,framemd5")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "hevc_frame_output.h", "VIVE_HEVC_FRAME_OUTPUT_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/hevcdec", groups=ROOTS, version3=False)
