from rate_control.build import ROOTS, library
from . import Package

package = Package("rate-control", "rate_control/ffmpeg.patch", "libavcodec/ratecontrol",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video,mpeg4",))
