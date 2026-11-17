"""Build the registered RealVideo 3/4 entropy decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build
from rv34_parser.build import FLAGS

ROOTS = {"coefficients.vive": ("rv34_coded_pattern", "rv34_coefficients"),
         "tables.vive": ("rv34_vlc_book", "rv34_vlc_set")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv34_entropy.h", "VIVE_RV34_ENTROPY_LOCAL",
                                extra_headers=(HERE.parent / "bitstream/state.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv34", groups=ROOTS, version3=False)
