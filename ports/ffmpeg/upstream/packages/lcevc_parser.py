from h26x.lcevc_parser.build import FLAGS, ROOTS, library
from . import Package

package = Package(feature="lcevc-parser", patch="h26x/lcevc_parser/ffmpeg.patch",
                  caller="libavcodec/lcevc_parser", roots=ROOTS, library=library,
                  native_options=FLAGS)
