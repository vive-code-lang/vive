"""Build the registered Sorenson Video 3 macroblock decoder."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"block.vive": ("svq3_macroblock",),
         "cache.vive": ("svq3_mb_small", "svq3_mb_neighbors", "svq3_mb_zero_motion",
                        "svq3_mb_reset", "svq3_mb_precision", "svq3_mb_residual_golomb", "svq3_mb_prepare_coeff")}
FLAGS = ("--enable-decoder=svq3", "--enable-demuxer=mov", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE.parent / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "svq3_macroblock.h", "VIVE_SVQ3_MACROBLOCK_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, (*FLAGS, "--enable-zlib"), library, unit="svq3", groups=ROOTS, version3=False)
