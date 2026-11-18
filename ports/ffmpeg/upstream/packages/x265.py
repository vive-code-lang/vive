from h26x.x265.build import FLAGS, ROOTS, library
from . import Package

CALLER = "libavcodec/libx265"
package = Package("x265", "h26x/x265/ffmpeg.patch", CALLER, ROOTS, library, FLAGS,
                  caller_conditions=((CALLER, "CONFIG_LIBX265_ENCODER"),),
                  native_gpl_pkgconfig=(("--enable-libx265", "x265"),))
