from h26x.hevc_arrays.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-arrays", "h26x/hevc_arrays/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, FLAGS)
