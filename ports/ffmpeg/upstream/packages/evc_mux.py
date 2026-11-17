from h26x.evc_mux.build import FLAGS, ROOTS, library
from . import Package

package = Package("evc-mux", "h26x/evc_mux/ffmpeg.patch", "libavformat/evc", ROOTS, library, FLAGS)
