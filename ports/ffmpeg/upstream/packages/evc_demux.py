from h26x.evc_demux.build import FLAGS, ROOTS, library
from . import Package

package = Package("evc-demux", "h26x/evc_demux/ffmpeg.patch", "libavformat/evcdec", ROOTS, library, FLAGS)
