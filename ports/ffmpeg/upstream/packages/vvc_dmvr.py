from h26x.vvc_dmvr.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-dmvr", "h26x/vvc_dmvr/ffmpeg.patch", "libavcodec/vvc/inter",
                  ROOTS, library, FLAGS)
