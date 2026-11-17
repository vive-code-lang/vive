"""Build FFmpeg's registered RGBA audio bit scope using checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"frame": ("bit_formats", "bit_config", "bit_colors", "bit_clear", "bit_activate", "bit_uninit"),
          "bits": ("bit_channel",)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=abitscope"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,format",
           "--enable-demuxer=pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le", "--enable-decoder=pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
           "--enable-encoder=rawvideo", "--enable-muxer=rawvideo,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    modules = (core / "std/ambient_f32.vive",)
    groups = [(HERE / (name+".vive"), roots, tuple(dict.fromkeys((HERE / (name+".vive"), *modules))))
              for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("abitscope.h", "adapter.h"), ("-fno-fast-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
