"""Build the FFmpeg tremolo and vibrato filters with checked Surface workers."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"oscillator.vive": ("modulation_config", "modulation_wave", "modulation_table"),
         "audio.vive": ("tremolo_row", "vibrato_row"),
         "frame.vive": ("modulation_frame",)}
FILTERS = "--enable-filter=tremolo,vibrato"
COMPONENTS = (FILTERS, "--enable-filter=aresample,asetnsamples,asplit,aformat,anullsink",
              "--enable-filter=aphaser,flanger,chorus",
              "--enable-demuxer=pcm_f64le", "--enable-decoder=pcm_f64le",
              "--enable-encoder=pcm_f64le", "--enable-muxer=pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc,
                                (*flags, "-fno-fast-math", "-frounding-math"), False,
                                ROOTS, "modulation.h", "VIVE_MODULATION_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
