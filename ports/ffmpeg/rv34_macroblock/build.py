"""Build the registered RV30/RV40 macroblock decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build
from rv34_parser.build import FLAGS

ROOTS = {"header.vive": ("rv34_macroblock", "rv34_mb_header", "rv34_mb_neighbors", "rv34_mb_edges"),
         "reconstruct.vive": ("rv34_reconstruct",)}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv34_macroblock.h", "VIVE_RV34_MACROBLOCK_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv34", groups=ROOTS, version3=False)
