from h26x.hevc_hvcc.build import DECODER, FLAGS, READER, library
from . import Package


package = Package("hevc-hvcc", "h26x/hevc_hvcc/ffmpeg.patch", "libavcodec/hevc/parse",
                  READER, library, FLAGS, additional_callers=(("libavcodec/hevc/hevcdec", DECODER),))
