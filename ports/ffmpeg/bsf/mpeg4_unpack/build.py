"""Build FFmpeg with the original or Vive registered MPEG-4 packed-B-frame filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"wire.vive": ("unpack_scan", "unpack_clear_marker"),
          "filter.vive": ("unpack_packet", "unpack_flush", "unpack_config")}
FLAGS = ["--enable-demuxer=avi,mov,m4v", "--enable-decoder=mpeg4,wrapped_avframe,rawvideo",
         "--enable-parser=mpeg4video", "--enable-bsf=mpeg4_unpack_bframes",
         "--enable-muxer=avi,m4v,md5,framecrc,framemd5,rawvideo,nut"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "unpack_vive.h", "VIVE_MPEG4_UNPACK_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE, FLAGS, library,
                            unit="bsf/mpeg4_unpack_bframes", groups=GROUPS)
