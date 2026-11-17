from h26x.vvc_alf.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link,compiler,cc,runtime):
    return build_library(link,runtime.parent,compiler,cc)


package=Package("vvc-alf","h26x/vvc_alf/ffmpeg.patch","libavcodec/vvc/dsp",
                tuple(n for roots in ROOTS.values() for n in roots),library,FLAGS)
