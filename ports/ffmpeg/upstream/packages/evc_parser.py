from h26x.evc_parser.build import FLAGS, ROOTS, library
from . import Package

package = Package("evc-parser", "h26x/evc_parser/ffmpeg.patch", "libavcodec/evc_parser", ROOTS, library, FLAGS)
