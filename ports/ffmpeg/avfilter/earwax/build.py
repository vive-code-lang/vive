"""Build FFmpeg's registered earwax filter with its checked stereo FIR."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"samples.vive": ("earwax_samples",), "frame.vive": ("earwax_frame",)}
FILTER = "--enable-filter=earwax"
OPTIONS = (FILTER, "--enable-filter=aformat,asetnsamples,aresample",
           "--enable-demuxer=pcm_s16le,wav", "--enable-decoder=pcm_s16le",
           "--enable-muxer=pcm_s16le,wav,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False,
                                ROOTS, "earwax.h", "VIVE_EARWAX_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False,
                            programs=("ffmpeg",))
