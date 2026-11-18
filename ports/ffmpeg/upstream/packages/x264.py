from h26x.x264.build import FLAGS, ROOTS, library
from . import Package

CALLER = "libavcodec/libx264"
package = Package("x264", "h26x/x264/ffmpeg.patch", CALLER, ROOTS, library, FLAGS,
                  caller_conditions=((CALLER, "CONFIG_LIBX264_ENCODER"),),
                  native_gpl_pkgconfig=(("--enable-libx264", "x264"),))
