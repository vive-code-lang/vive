from h26x.vvc_intra_predict.build import FILTERS, FLAGS, PREDICT, library
from . import Package


package = Package("vvc-intra-predict", "h26x/vvc_intra_predict/ffmpeg.patch", "libavcodec/vvc/dsp",
                  (*PREDICT, *FILTERS), library, FLAGS)
