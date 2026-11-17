from h26x.hevc_quant.build import ROOTS, library
from . import Package


package = Package("hevc-quant", "h26x/hevc_quant/ffmpeg.patch", "libavcodec/hevc/cabac",
                  ROOTS, library, ("--enable-decoder=hevc",))
