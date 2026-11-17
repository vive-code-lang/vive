from h26x.avc_cabac.build import FLAGS, GROUPS, library as build_library
from . import Package

MACROBLOCK = tuple(root for names in GROUPS.values() for root in names)


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("avc-cabac", "h26x/avc_cabac/ffmpeg.patch", "libavcodec/h264_cabac",
                  (), library, FLAGS,
                  configured_roots=tuple(("CONFIG_LIBVIVE_AVC_CABAC", root) for root in MACROBLOCK))
