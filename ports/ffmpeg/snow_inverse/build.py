"""Build Snow's streaming inverse wavelets and coefficient row pool."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"kernels.vive": ("snow_inverse_lift", "snow_inverse_vertical97", "snow_inverse_row",
                          "snow_inverse_packed_row", "snow_inverse_packed_vertical"),
         "pool.vive": ("snow_pool_init", "snow_pool_load", "snow_pool_release", "snow_pool_flush",
                       "snow_pool_destroy"),
         "schedule.vive": ("snow_inverse_begin", "snow_inverse_slice", "snow_inverse_picture")}
FLAGS = ("--enable-encoder=snow", "--enable-decoder=snow,rawvideo",
         "--enable-demuxer=rawvideo,nut,avi", "--enable-muxer=nut,avi,framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "snow_inverse.h", "VIVE_SNOW_INVERSE_LOCAL",
                                extra_headers=(HERE / "pool_adapter.h", HERE / "snow_inverse_dsp.h"))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="snow_dwt", groups=ROOTS, version3=False)
