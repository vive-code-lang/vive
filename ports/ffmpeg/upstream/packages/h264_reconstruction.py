from h26x.avc_mb.build import FLAGS, GROUPS, library as build_library
from . import Package


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc)


package = Package("avc-mb", "h26x/avc_mb/ffmpeg.patch", "libavcodec/h264_mb",
                  tuple(root for roots in GROUPS.values() for root in roots), library, FLAGS)
