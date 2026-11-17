from h26x.rtp_h261_h263.build import FLAGS, H261, H263, RFC2190, library
from . import Package

package = Package("rtp-h261-h263", "h26x/rtp_h261_h263/ffmpeg.patch",
                  "libavformat/rtpenc_h261", H261, library, FLAGS,
                  additional_callers=(("libavformat/rtpenc_h263", H263),
                                      ("libavformat/rtpenc_h263_rfc2190", RFC2190)))
