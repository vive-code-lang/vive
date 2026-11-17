from h26x.rtp_h26x_encode.build import FLAGS, ROOTS, library
from . import Package

package = Package("rtp-h26x-encode", "h26x/rtp_h26x_encode/ffmpeg.patch",
                  "libavformat/rtpenc_h264_hevc", ROOTS, library, FLAGS)
