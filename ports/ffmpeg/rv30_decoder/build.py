"""Build the registered RealVideo 3 decoder syntax and loop filter."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"syntax.vive": ("rv30_slice", "rv30_intra", "rv30_mb_type", "rv30_extra"),
         "filter.vive": ("rv30_filter_masks", "rv30_filter_plane")}
FLAGS = ("--enable-decoder=rv30", "--enable-parser=rv34", "--enable-demuxer=rm",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE.parent / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv30_decoder.h", "VIVE_RV30_DECODER_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv30", groups=ROOTS, version3=False)
