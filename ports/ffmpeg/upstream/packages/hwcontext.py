"""Generic device ownership, hardware-frame allocation, mapping and transfer."""
from avutil.hwcontext.build import ROOTS, library
from . import Package

package = Package("hwcontext", "avutil/hwcontext/ffmpeg.patch", "libavutil/hwcontext", ROOTS, library, ())
