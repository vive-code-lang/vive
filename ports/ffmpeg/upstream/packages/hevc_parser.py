from h26x.hevc_parser.build import FLAGS, ORDER, PARSER, library
from . import Package


package = Package("hevc-parser", "h26x/hevc_parser/ffmpeg.patch", "libavcodec/hevc/parser",
                  PARSER, library, FLAGS, additional_callers=(("libavcodec/hevc/ps", ORDER),))
