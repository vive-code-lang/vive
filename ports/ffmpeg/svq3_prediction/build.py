"""Build the registered Sorenson Video 3 inter prediction and block reconstruction."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build
from svq3_decoder.build import FLAGS

ROOTS = {"motion.vive": ("svq3_motion", "svq3_project"), "reconstruct.vive": ("svq3_reconstruct",)}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "svq3_prediction.h", "VIVE_SVQ3_PREDICTION_LOCAL",
                                extra_headers=(HERE.parent / "bitstream/state.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, (*FLAGS, "--enable-zlib"), library, unit="svq3", groups=ROOTS, version3=False)
