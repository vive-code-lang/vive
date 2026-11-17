from h26x.vvc_reconstruct.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-reconstruct", "h26x/vvc_reconstruct/ffmpeg.patch", "libavcodec/vvc/intra",
                  ROOTS, library, FLAGS)
