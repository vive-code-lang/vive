"""Build the registered speech normalizer from its checked half-wave and gain workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"periods.vive": ("speech_analyze",),
          "frame.vive": ("speech_initialize", "speech_activate", "speech_config", "speech_uninit", "speech_command"),
          "render.vive": ("speech_render", "speech_scale")}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=speechnorm"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,asettb,asendcmd,asplit,anull,anullsink",
           "--enable-demuxer=pcm_f32le,pcm_f64le,pcm_s16le", "--enable-decoder=pcm_f32le,pcm_f64le,pcm_s16le",
           "--enable-encoder=pcm_f32le,pcm_f64le,pcm_s16le,rawvideo",
           "--enable-muxer=pcm_f32le,pcm_f64le,pcm_s16le,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    numeric = (HERE / "periods.vive", core / "std/ambient_f32.vive", core / "std/ambient_f64.vive")
    groups = [(HERE / name, roots, tuple(dict.fromkeys((HERE / name, *numeric)))) for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("speechnorm.h", "adapter.h"), ("-fno-fast-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
