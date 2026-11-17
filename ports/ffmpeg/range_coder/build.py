"""Build FFmpeg with the checked shared range coder used by Snow and FFV1."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"probability.vive": ("rac_probabilities",),
         "arithmetic.vive": ("rac_start", "rac_refill", "rac_get", "rac_write_bytes", "rac_renorm",
                             "rac_put", "rac_finish", "rac_count")}
INITIALIZE = ("rac_start", "rac_probabilities", "rac_finish", "rac_write_bytes")
FLAGS = ("--enable-encoder=snow,ffv1,pgmyuv", "--enable-decoder=snow,ffv1,rawvideo,pgmyuv,pcm_s16le",
         "--enable-parser=ffv1", "--enable-demuxer=nut,avi,matroska,mxf,rawvideo,image2,pcm_s16le",
         "--enable-filter=setdar", "--enable-muxer=nut,avi,matroska,mxf,image2,crc,framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "range_coder.h", "VIVE_RANGE_CODER_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rangecoder", groups={"": INITIALIZE}, version3=False)
