from h26x.avc_cavlc_residual.build import FLAGS, GROUPS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("avc-cavlc-residual", "h26x/avc_cavlc_residual/ffmpeg.patch",
                  "libavcodec/h264_cavlc", GROUPS["residual.vive"], library, FLAGS)
