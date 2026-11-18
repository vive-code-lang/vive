from h26x.vvc_sao.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-sao", "h26x/vvc_sao/ffmpeg.patch", "libavcodec/vvc/dsp",
                  ROOTS, library, FLAGS, shared_products=(("hevc_filter.h", "h26x/hevc_dsp"),))
