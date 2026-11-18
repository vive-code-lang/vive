from h26x.vvc_alf_control.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc)


package = Package("vvc-alf-control", "h26x/vvc_alf_control/ffmpeg.patch", "libavcodec/vvc/filter",
                  tuple(root for group in ROOTS.values() for root in group), library, FLAGS)
