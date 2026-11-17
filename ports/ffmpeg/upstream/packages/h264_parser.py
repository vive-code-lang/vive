from h26x.avc_parser.build import FLAGS, GROUPS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("avc-parser", "h26x/avc_parser/ffmpeg.patch", "libavcodec/h264_parser",
                  tuple(root for group in GROUPS.values() for root in group), library, FLAGS)
