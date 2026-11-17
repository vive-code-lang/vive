"""Build the registered Dynamic Audio Normalizer and its gain-history workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {
    "config": ("dyna_init", "dyna_init_channels", "dyna_config", "dyna_command"),
    "analysis": ("dyna_window", "dyna_analysis", "dyna_slice", "dyna_emit_one", "dyna_update_one"),
    "frame": ("dyna_activate", "dyna_uninit"),
    "samples": ("dyna_measure", "dyna_dc", "dyna_compress", "dyna_pad", "dyna_amplify"),
}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=dynaudnorm"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,asettb,asendcmd,asplit,anull,anullsink",
           "--enable-demuxer=pcm_f64le,pcm_s16le", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-encoder=pcm_f64le,pcm_s16le,rawvideo", "--enable-muxer=pcm_f64le,pcm_s16le,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    native_int = core / "std/native/float_to_int.vive"
    numerics = (HERE / "history.vive", HERE / "samples.vive", native_int, core / "std/ambient_f64.vive")
    groups = [(HERE / (name + ".vive"), roots, tuple(dict.fromkeys((HERE / (name + ".vive"), *numerics))))
              for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("dynaudnorm.h", "samples_adapter.h", "adapter.h"), ("-fno-fast-math", *flags),
                          asm_modules={source: (native_int,) for source, _, _ in groups})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
