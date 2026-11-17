from h26x.rtp_hevc_decode.build import FLAGS, PACKET, SDP, library
from . import Package

package = Package("rtp-hevc-decode", "h26x/rtp_hevc_decode/ffmpeg.patch", "libavformat/rtpdec_hevc",
                  (*PACKET, *SDP), library, FLAGS)
