"""Build FFmpeg's registered RGBA stereo phase meter using checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {'phase': ('phase_prepare','phase_measure'), 'frame': ('phase_init','phase_formats','phase_input','phase_output','phase_activate','phase_uninit')}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=aphasemeter"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,format,anull,anullsink,nullsink,ametadata",
           "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le",
           "--enable-encoder=rawvideo,pcm_f32le", "--enable-muxer=rawvideo,framecrc,pcm_f32le,null")


def build_library(out, core, native, cc, flags, local):
    modules = (HERE / 'phase.vive', core / "std/ambient_f32.vive",)
    groups = [(HERE / (name+".vive"), roots, tuple(dict.fromkeys((HERE / (name+".vive"), *modules))))
              for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("aphasemeter.h", "adapter.h"), ("-fno-fast-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
