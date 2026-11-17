from h26x.hevc_entry.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-entry", "h26x/hevc_entry/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, FLAGS)
