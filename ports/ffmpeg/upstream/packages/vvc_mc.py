from h26x.vvc_mc.build import CONTROL, FLAGS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("vvc-mc", "h26x/vvc_mc/ffmpeg.patch", "libavcodec/vvc/inter", CONTROL, library, FLAGS)
