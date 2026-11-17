from h26x.evc_xevd.build import ROOTS, library
from . import Package

CALLER = "libavcodec/libxevd"
package = Package("evc-xevd", "h26x/evc_xevd/ffmpeg.patch", CALLER, ROOTS, library,
                  caller_conditions=((CALLER, "CONFIG_LIBXEVD_DECODER"),))
