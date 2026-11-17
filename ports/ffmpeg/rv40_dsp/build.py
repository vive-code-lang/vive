"""Build the registered RealVideo 4 motion DSP provider."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build
from rv34_parser.build import FLAGS

ROOTS = {"pixels.vive": ("rv40_qpel_support", "rv40_qpel", "rv40_chroma", "rv40_weight"),
         "filter.vive": ("rv40_edge_strength", "rv40_edge_weak", "rv40_edge_strong")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv40_dsp.h", "VIVE_RV40_DSP_LOCAL",
                                extra_headers=(HERE / "rv40_filter_adapter.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv40dsp", groups=ROOTS, version3=False)
