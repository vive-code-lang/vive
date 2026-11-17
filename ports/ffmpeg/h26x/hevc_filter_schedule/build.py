"""Build FFmpeg's registered HEVC loop filter with checked CTB scheduling."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"schedule.vive": ("hevc_filter_schedule",)}
FLAGS = ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "hevc_filter_schedule.h", "VIVE_HEVC_FILTER_SCHEDULE_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/filter", groups=ROOTS, version3=False)
