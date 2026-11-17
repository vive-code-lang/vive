from h26x.vvc_sei.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-sei", "h26x/vvc_sei/ffmpeg.patch", "libavcodec/vvc/sei",
                  ROOTS, library, FLAGS)
