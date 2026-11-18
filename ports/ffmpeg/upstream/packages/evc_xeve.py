from h26x.evc_xeve.build import ROOTS, library
from . import Package


CALLER = "libavcodec/libxeve"
package = Package("evc-xeve", "h26x/evc_xeve/ffmpeg.patch", CALLER, ROOTS,
                  library, (), caller_conditions=((CALLER, "CONFIG_LIBXEVE_ENCODER"),))
