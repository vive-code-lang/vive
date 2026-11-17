"""Register the Surface VP8 packet-header parser in libavcodec."""
from vp8.parser.build import LIBRARY, ROOTS
from . import Package, external_archive

package = Package(
    feature="vp8-parser", patch="vp8/parser/ffmpeg.patch",
    caller="libavcodec/vp8_parser", roots=ROOTS, library=external_archive(LIBRARY.build),
    native_options=("--enable-parser=vp8",),
)
