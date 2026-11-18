"""Bind the VVC unscaled fractional-pixel callbacks to the shared H.26x interpolation."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from h26x.vvc_mc.build import FLAGS

ROOTS = {"pixels.vive": ("vvc_fir_windows", "vvc_fir_block", "vvc_fir_compose")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "vvc_interpolation.h", "VIVE_VVC_FIR_LOCAL",
                                extra_headers=(HERE / "vvc_fir_callbacks.h", HERE / "vvc_fir_platform.h"))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vvc/dsp", groups=ROOTS, version3=False)
