from h26x.avc_direct.build import CALLERS, FLAGS, library as build_library
from . import Package


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc)


package = Package("avc-direct", "h26x/avc_direct/ffmpeg.patch", "libavcodec/h264_direct",
                  tuple(root for group in CALLERS.values() for root in group), library, FLAGS)
