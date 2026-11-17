"""Build FFmpeg's registered RGBA stereo vectorscope using checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"frame": ("vector_formats", "vector_hop", "vector_geometry", "vector_clear", "vector_job", "vector_activate"),
          "project": ("vector_project",), "lines": ("vector_fade",)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=avectorscope"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,format,asendcmd",
           "--enable-demuxer=pcm_f32le,pcm_s16le", "--enable-decoder=pcm_f32le,pcm_s16le",
           "--enable-encoder=rawvideo", "--enable-muxer=rawvideo,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    native_int = core / "std/native/float_to_int.vive"
    modules = (HERE / "lines.vive", core / "std/ambient_f32.vive", core / "std/ambient_f64.vive", native_int)
    groups = [(HERE / (name+".vive"), roots, tuple(dict.fromkeys((HERE / (name+".vive"), *modules))))
              for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("avectorscope.h", "adapter.h"), ("-fno-fast-math", *flags),
                          asm_modules={HERE / "project.vive": (native_int,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
