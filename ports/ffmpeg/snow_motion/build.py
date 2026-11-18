"""Build FFmpeg's registered Snow block prediction and overlap reconstruction."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"motion.vive": ("snow_fractional",), "block.vive": ("snow_predict", "snow_overlap", "snow_blend_row"),
         "picture.vive": ("snow_predict_slice", "snow_key_line", "snow_predict_window")}
FLAGS = ("--enable-encoder=snow", "--enable-decoder=snow,rawvideo", "--enable-demuxer=nut,avi,rawvideo",
         "--enable-muxer=nut,avi,framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "snow_motion.h", "VIVE_SNOW_MOTION_LOCAL",
                                extra_headers=[HERE / n for n in ("picture_api.h", "snow_picture.h", "picture_adapter.h")])


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="snow", groups=ROOTS, version3=False)
