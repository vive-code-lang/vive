"""Build VVC inter motion compensation and prediction scheduling."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

CONTROL = ("vvc_mc_raw", "vvc_mc_single", "vvc_mc_pair")
ROOTS = {"motion.vive": ("vvc_mc_window", *CONTROL)}
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc,mov",
         "--enable-muxer=framecrc,framemd5")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "vvc_mc.h", "VIVE_VVC_MC_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vvc/inter",
                            groups={"motion.vive": CONTROL}, version3=False)
