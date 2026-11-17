from h26x.rtp_avc_decode.build import FLAGS, WIRE, library
from h26x.rtp_avc_decode.sdp.build import ROOTS as SDP
from . import Package

package = Package("rtp-avc-decode", "h26x/rtp_avc_decode/ffmpeg.patch", "libavformat/rtpdec_h264",
                  (*WIRE, *SDP), library, FLAGS)
