from h26x.hevc_tree.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("hevc-tree", "h26x/hevc_tree/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, FLAGS)
