from h26x.hevc_scaling.build import ROOTS, library
from . import Package


package = Package("hevc-scaling", "h26x/hevc_scaling/ffmpeg.patch", "libavcodec/hevc/ps",
                  ROOTS, library, ("--enable-parser=hevc", "--enable-decoder=hevc"))
