from h26x.hevc_formats.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-formats", "h26x/hevc_formats/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, FLAGS)
