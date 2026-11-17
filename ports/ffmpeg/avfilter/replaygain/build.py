"""Build the registered ReplayGain scanner and its twenty sample-rate profiles."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FRAME = ("replaygain_formats", "replaygain_config", "replaygain_frame", "replaygain_request")
ROOTS = ("replaygain_analyze", *FRAME)
FILTERS = "--enable-filter=replaygain"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,asplit,anull",
           "--enable-demuxer=pcm_f32le,pcm_s16le", "--enable-decoder=pcm_f32le,pcm_s16le",
           "--enable-encoder=pcm_f32le,pcm_s16le,rawvideo", "--enable-muxer=pcm_f32le,pcm_s16le,framecrc")


def build_library(out, core, native, cc, flags, local):
    analysis, frame = HERE / "analysis.vive", HERE / "frame.vive"
    native_int = core / "std/native/float_to_int.vive"
    numerics = (analysis, native_int, core / "std/ambient_f32.vive", core / "std/ambient_f64.vive")
    return filter_library(HERE, out, native, cc, core / "runtime",
                          ((analysis, ("replaygain_analyze",), numerics), (frame, FRAME, (frame, *numerics))),
                          ("replaygain.h", "adapter.h"), ("-fno-fast-math", *flags),
                          asm_modules={analysis: (native_int,), frame: (native_int,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
