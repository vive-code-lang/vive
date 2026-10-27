"""Build the shared JPEG-LS encoder and decoder state in the original FFmpeg tools."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"state.vive": ("jls_parameters", "jls_contexts", "jls_reset")}
FLAGS = ["--enable-demuxer=image2,image2pipe,rawvideo", "--enable-decoder=jpegls,rawvideo",
         "--enable-parser=mjpeg", "--enable-encoder=jpegls", "--enable-filter=scale,format",
         "--enable-muxer=image2,image2pipe,rawvideo,framecrc,framemd5,md5"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "jpegls_state_vive.h", "VIVE_JPEGLS_STATE_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE, FLAGS, library,
                            unit="jpegls", groups=GROUPS)
