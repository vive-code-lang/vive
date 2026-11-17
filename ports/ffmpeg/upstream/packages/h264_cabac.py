from h26x.avc_cabac.build import FLAGS, GROUPS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("avc-cabac", "h26x/avc_cabac/ffmpeg.patch", "libavcodec/h264_cabac",
                  tuple(root for roots in GROUPS.values() for root in roots), library, FLAGS)
