from avfilter.afftdn.build import ROOTS, library
from . import Package, roots

package = Package(
    feature="afftdn", patch="avfilter/afftdn/ffmpeg.patch", caller="libavfilter/af_afftdn",
    roots=roots(ROOTS), library=library, native_options=("--enable-filter=afftdn",),
)
