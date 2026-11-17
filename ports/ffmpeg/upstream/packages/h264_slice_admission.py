from h26x.avc_slice_admission.build import CALLERS, FLAGS, library as build_library
from . import Package


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc)


package = Package("avc-slice-admission", "h26x/avc_slice_admission/ffmpeg.patch", "libavcodec/h264_slice",
                  tuple(root for group in CALLERS.values() for root in group), library, FLAGS)
