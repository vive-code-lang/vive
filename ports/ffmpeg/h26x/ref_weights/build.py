"""Build FFmpeg's shared H.264 reference-list counts and prediction weights."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"reference.vive": ("avc_ref_counts", "avc_ref_weights")}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=rawvideo,framecrc")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "vive_ref_weights.h", "VIVE_REF_WEIGHTS_LOCAL",
                                extra_headers=(HERE.parent / "bit_context.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="h264_parse", groups=ROOTS,
                            version3=False)
