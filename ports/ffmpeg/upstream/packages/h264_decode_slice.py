from h26x.avc_decode_slice.build import FLAGS, GROUPS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("avc-decode-slice", "h26x/avc_decode_slice/ffmpeg.patch",
                  "libavcodec/h264_slice", GROUPS["decode.vive"], library, FLAGS)
