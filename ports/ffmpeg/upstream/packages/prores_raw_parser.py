"""Register the Surface ProRes RAW frame-header parser in libavcodec."""
from prores.raw_parser.build import LIBRARY, ROOTS
from . import Package, external_archive

package = Package(
    feature="prores-raw-parser", patch="prores/raw_parser/ffmpeg.patch",
    caller="libavcodec/prores_raw_parser", roots=ROOTS, library=external_archive(LIBRARY.build),
    native_options=("--enable-parser=prores_raw",),
)
