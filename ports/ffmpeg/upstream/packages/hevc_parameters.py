from h26x.hevc_parameters.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-parameters", "h26x/hevc_parameters/ffmpeg.patch", "libavcodec/hevc/ps",
                  ROOTS, library, FLAGS)
