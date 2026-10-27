"""Build the registered QuickTime Motion JPEG-A packet filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"wire.vive": ("mjpega_plan", "mjpega_write"), "filter.vive": ("mjpega_filter",)}
FLAGS = ["--enable-demuxer=avi,mov,mjpeg,image2,image2pipe,matroska,smjpeg,nc,mp3,wtv",
         "--enable-decoder=mjpeg,mjpegb,rawvideo,wrapped_avframe", "--enable-encoder=mjpeg",
         "--enable-parser=mjpeg", "--enable-bsf=mjpega_dump_header,mjpeg2jpeg",
         "--enable-muxer=mjpeg,image2,image2pipe,avi,mov,matroska,md5,framecrc,framemd5,rawvideo,nut"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "mjpega_vive.h", "VIVE_MJPEGA_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE, FLAGS, library,
                            unit="bsf/mjpega_dump_header", groups=GROUPS)
