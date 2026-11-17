"""Build FFmpeg's registered RGBA audio volume display using checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"frame": ("show_start", "show_formats", "show_input", "show_output", "show_channel", "show_activate"),
          "levels": ("show_gradient",), "raster": ("show_background", "show_fade_table", "show_label")}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=showvolume"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,format",
           "--enable-demuxer=pcm_f32le,pcm_s16le", "--enable-decoder=pcm_f32le,pcm_s16le",
           "--enable-encoder=rawvideo", "--enable-muxer=rawvideo,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    modules = (HERE / "levels.vive", HERE / "raster.vive", core / "std/ambient_f32.vive", core / "std/ambient_f64.vive")
    groups = [(HERE / (name+".vive"), roots, tuple(dict.fromkeys((HERE / (name+".vive"), *modules))))
              for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("showvolume.h", "adapter.h"), ("-fno-fast-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
