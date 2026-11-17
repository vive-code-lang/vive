"""Build FFmpeg's native G.722 registrations with the checked G.722 kernels."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from bsf import annexb_build

ROOTS = {"settings.vive": ("g722_settings",),
         "codec.vive": ("g722_init", "g722_decode", "g722_encode"),
         "trellis.vive": ("g722_trellis",)}
DECODER = ("g722_init", "g722_decode")
ENCODER = ("g722_init", "g722_settings", "g722_encode", "g722_trellis")
FLAGS = ["--enable-decoder=adpcm_g722,pcm_s16le", "--enable-encoder=adpcm_g722",
         "--enable-demuxer=wav,g722", "--enable-muxer=wav,g722,pcm_s16le,framemd5,framecrc",
         "--enable-filter=aresample,aformat"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "g722_surface.h", "VIVE_G722_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
