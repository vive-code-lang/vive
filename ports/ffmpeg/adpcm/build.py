"""Build the registered Yamaha ADPCM and Dreamcast AICA audio decoders."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"yamaha.vive": ("yamaha_packet", "yamaha_plane")}
FLAGS = ["--enable-decoder=adpcm_yamaha,adpcm_aica,pcm_s16le",
         "--enable-encoder=adpcm_yamaha", "--enable-demuxer=wav,genh,dcstr,mmf",
         "--enable-muxer=wav,pcm_s16le", "--enable-filter=aresample,aformat"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "adpcm_surface.h", "VIVE_ADPCM_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="adpcm", groups=ROOTS, version3=False)
