from h26x.hevc_frame_output.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("hevc-frame-output", "h26x/hevc_frame_output/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  tuple(root for group in ROOTS.values() for root in group), library, FLAGS)
