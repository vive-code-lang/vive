"""Build the registered AVI1 MJPEG to JFIF filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from bsf.mjpegadump.build import FLAGS

GROUPS = {"wire.vive": ("jfif_shape", "jfif_header", "jfif_write"), "filter.vive": ("jfif_filter",)}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "jfif_vive.h", "VIVE_JFIF_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE, FLAGS, library,
                            unit="bsf/mjpeg2jpeg", groups=GROUPS)
