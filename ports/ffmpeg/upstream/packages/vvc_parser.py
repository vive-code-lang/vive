from h26x.vvc_parser.build import ROOTS, library
from . import Package

package = Package(feature="vvc-parser", patch="h26x/vvc_parser/ffmpeg.patch",
                  caller="libavcodec/vvc_parser", roots=ROOTS, library=library,
                  native_options=("--enable-parser=vvc", "--enable-decoder=vvc", "--enable-demuxer=vvc"))
