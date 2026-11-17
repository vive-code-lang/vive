from h26x.hevc_cross.build import ROOTS, library
from . import Package


package = Package("hevc-cross", "h26x/hevc_cross/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, ("--enable-decoder=hevc",),
                  additional_callers=(("libavcodec/hevc/cabac", ("hevc_cross_apply",)),))
