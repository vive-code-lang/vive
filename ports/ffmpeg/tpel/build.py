"""Build Sorenson Video 3's registered third-pixel prediction tables."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build
from svq3_decoder.build import FLAGS

ROOTS = {"predict.vive": ("tpel_predict",)}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "tpel_vive.h", "VIVE_TPEL_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, (*FLAGS, "--enable-zlib"), library, unit="tpeldsp", groups=ROOTS, version3=False)
