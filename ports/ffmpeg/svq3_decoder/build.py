"""Build the registered Sorenson Video 3 residual coefficient reader."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"residual.vive": ("svq3_block",)}
FLAGS = ("--enable-decoder=svq3", "--enable-demuxer=mov", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE.parent / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "svq3_decoder.h", "VIVE_SVQ3_DECODER_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, (*FLAGS, "--enable-zlib"), library, unit="svq3", groups=ROOTS, version3=False)
