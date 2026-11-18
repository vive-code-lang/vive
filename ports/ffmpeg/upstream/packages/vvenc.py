from h26x.vvenc.build import ROOTS, library
from . import Package


CALLER = "libavcodec/libvvenc"
package = Package("vvenc", "h26x/vvenc/ffmpeg.patch", CALLER, ROOTS, library, (),
                  caller_conditions=((CALLER, "CONFIG_LIBVVENC_ENCODER"),))
