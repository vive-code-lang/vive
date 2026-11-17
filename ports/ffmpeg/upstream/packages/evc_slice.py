from h26x.evc_slice.build import FLAGS, ROOTS, library
from . import Package

package = Package("evc-slice", "h26x/evc_slice/ffmpeg.patch", "libavcodec/evc_parse", ROOTS, library, FLAGS)
