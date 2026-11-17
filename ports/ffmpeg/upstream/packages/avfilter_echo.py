from avfilter.echo.build import ROOTS, library
from . import Package, roots

package = Package(
    feature="echo", patch="avfilter/echo/ffmpeg.patch", caller="libavfilter/af_aecho",
    roots=roots(ROOTS), library=library, native_options=("--enable-filter=aecho",),
)
