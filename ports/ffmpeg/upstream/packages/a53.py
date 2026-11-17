from h26x.a53.build import FLAGS, ROOTS, library
from . import Package

package = Package("a53", "h26x/a53/ffmpeg.patch", "libavcodec/atsc_a53", ROOTS, library, FLAGS)
