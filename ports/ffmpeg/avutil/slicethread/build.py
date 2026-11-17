"""Build the shared FFmpeg slice worker pool."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"slices.vive": ("avslice_create", "avslice_execute", "avslice_free", "avslice_worker")}
FLAGS = ("--enable-filter=hflip,transpose", "--enable-decoder=h264,mpeg2video,rawvideo",
         "--enable-parser=h264,mpegvideo", "--enable-demuxer=h264,mpegvideo,rawvideo", "--enable-muxer=framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "vive_slicethread.h", "VIVE_AVSLICE_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
