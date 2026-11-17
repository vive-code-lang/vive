"""Build FFmpeg's registered streaming waveform and single-picture filters using checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"config": ("wave_init", "wave_formats", "wave_config", "wave_colors", "wave_picture_config", "wave_clear"),
          "draw": ("wave_stream", "wave_accumulate"),
          "frame": ("wave_activate", "wave_picture_input", "wave_picture_request", "wave_uninit")}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=showwaves,showwavespic"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,format",
           "--enable-demuxer=pcm_f32le,pcm_s16le", "--enable-decoder=pcm_f32le,pcm_s16le",
           "--enable-encoder=rawvideo", "--enable-muxer=rawvideo,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    modules = (HERE / "raster.vive", core / "std/ambient_f64.vive")
    groups = [(HERE / (name+".vive"), roots, tuple(dict.fromkeys((HERE / (name+".vive"), *modules))))
              for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("showwaves.h", "adapter.h"), ("-fno-fast-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
