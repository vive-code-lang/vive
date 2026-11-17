from avformat.rtp_mux.build import FLAGS, ROOTS, library
from . import Package

package = Package("rtp-mux", "avformat/rtp_mux/ffmpeg.patch", "libavformat/rtpenc", ROOTS, library, FLAGS)
