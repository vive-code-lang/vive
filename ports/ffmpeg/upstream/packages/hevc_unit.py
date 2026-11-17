from h26x.hevc_unit.build import ROOTS, library
from . import Package


package = Package("hevc-unit", "h26x/hevc_unit/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, ("--enable-decoder=hevc",))
