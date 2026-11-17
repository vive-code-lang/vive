from h26x.avc_cabac.build import FLAGS, GROUPS, library as build_library
from . import Package

MACROBLOCK = tuple(root for names in GROUPS.values() for root in names)
ARITHMETIC = ("h26x_decision", "h26x_bypass_field", "h26x_bypass_sign", "h26x_terminate")


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


# With the registered macroblock worker, checked syntax performs arithmetic
# in the Surface call graph. The stock macroblock instead imports binary
# operations from the separately registered shared CABAC provider.
package = Package("avc-cabac", "h26x/avc_cabac/ffmpeg.patch", "libavcodec/h264_cabac",
                  (), library, FLAGS,
                  configured_roots=(tuple(("CONFIG_LIBVIVE_AVC_CABAC", root) for root in MACROBLOCK) +
                                    tuple(("!CONFIG_LIBVIVE_AVC_CABAC", root) for root in ARITHMETIC)))
