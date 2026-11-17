"""Build the shared Snow forward wavelet transform and motion metrics into FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"wavelet.vive": ("snow_forward_dwt", "snow_wavelet_score")}
FLAGS = ("--enable-encoder=snow,mpeg4", "--enable-decoder=snow,mpeg4,rawvideo",
         "--enable-parser=mpeg4video", "--enable-demuxer=rawvideo,m4v,nut,avi",
         "--enable-muxer=nut,m4v,framecrc")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "me_wavelet.h", "VIVE_ME_WAVELET_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="snow_dwt", groups=ROOTS, version3=False)
