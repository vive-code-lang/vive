from h26x.rtp_h261_h263_receive.build import FLAGS, MODERN, PICTURE, library
from . import Package

package = Package("rtp-h261-h263-receive", "h26x/rtp_h261_h263_receive/ffmpeg.patch",
                  "libavformat/rtpdec_h261", PICTURE, library, FLAGS,
                  additional_callers=(("libavformat/rtpdec_h263", MODERN),
                                      ("libavformat/rtpdec_h263_rfc2190", PICTURE)))
