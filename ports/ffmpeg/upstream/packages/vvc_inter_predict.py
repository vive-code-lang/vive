from h26x.vvc_inter_predict.build import BLOCKS, FLAGS, REGULAR, library
from . import Package


package = Package("vvc-inter-predict", "h26x/vvc_inter_predict/ffmpeg.patch", "libavcodec/vvc/inter",
                  (*REGULAR, *BLOCKS), library, FLAGS)
