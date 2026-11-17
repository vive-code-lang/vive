"""Build the registered G.726 and G.726LE ADPCM encoders and decoders."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from bsf import annexb_build

ROOTS = {"codec.vive": ("g726_reset", "g726_size", "g726_decode", "g726_encode")}
FLAGS = ["--enable-encoder=adpcm_g726,adpcm_g726le",
         "--enable-decoder=adpcm_g726,adpcm_g726le,pcm_s16le",
         "--enable-demuxer=g726,g726le,wav", "--enable-muxer=g726,g726le,wav,framemd5,pcm_s16le",
         "--enable-filter=aresample,aformat"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "g726_surface.h", "VIVE_G726_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="g726", groups=ROOTS, version3=False)
