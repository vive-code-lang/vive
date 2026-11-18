from h26x.legacy_parser.build import FLAGS, ROOTS, library
from . import Package

package = Package("legacy-parser", "h26x/legacy_parser/ffmpeg.patch", "libavcodec/h261_parser", ROOTS,
                  library, FLAGS, additional_callers=(("libavcodec/h263_parser", ROOTS),))
