"""Build the registered FFmpeg audio derivative and integral filters."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"row.vive": ("derivative_row",), "frame.vive": ("derivative_frame",)}
FILTERS = "--enable-filter=aderivative,aintegral"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,aresample",
              "--enable-demuxer=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-decoder=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-muxer=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc,
                                (*flags, "-fno-fast-math"), False, ROOTS,
                                "derivative.h", "VIVE_DERIVATIVE_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False,
                            programs=("ffmpeg",))
