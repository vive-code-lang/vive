"""Build the registered LucasArts VIMA decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {"decode.vive": ("vima_header", "vima_decode")}
FLAGS = ["--enable-decoder=adpcm_vima", "--enable-demuxer=smush",
         "--enable-muxer=framecrc,pcm_s16le", "--enable-filter=aresample,aformat"]


def library(link, core, compiler, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, link, core, compiler, cc, cflags, local_exports,
                                ROOTS, "vima_surface.h", "VIVE_VIMA_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vima", groups=ROOTS, version3=False)
