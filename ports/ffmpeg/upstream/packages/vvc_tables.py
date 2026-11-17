from h26x.vvc_tables.build import library
from . import Package

package = Package(feature="vvc-tables", patch="h26x/vvc_tables/ffmpeg.patch",
                  caller="libavcodec/vvc/data", roots=(), library=library,
                  native_options=("--enable-decoder=vvc",))
