from h26x.hevc_decode.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-decode", "h26x/hevc_decode/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, FLAGS)
