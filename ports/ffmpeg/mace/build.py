"""Build the original FFmpeg MACE3 and MACE6 audio decoders."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"decode.vive": ("mace_channels", "mace_packet", "mace_plane")}
FLAGS = ["--enable-demuxer=mov", "--enable-decoder=mace3,mace6,pcm_s16le",
         "--enable-muxer=pcm_s16le,framemd5", "--enable-filter=aresample,aformat"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "mace.h", "VIVE_MACE_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="mace", groups=ROOTS, version3=False)
