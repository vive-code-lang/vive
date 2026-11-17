"""Build the registered RealVideo 4 decoder syntax, codebooks and row filter."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"tables.vive": ("rv40_tables",), "syntax.vive": ("rv40_slice", "rv40_intra", "rv40_mb"),
         "filter.vive": ("rv40_filter_masks", "rv40_filter_plane")}
FLAGS = ("--enable-decoder=rv40", "--enable-parser=rv34", "--enable-demuxer=rm",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE.parent / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "rv40_decoder.h", "VIVE_RV40_DECODER_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv40", groups=ROOTS, version3=False)
