from avfilter.tempo.build import ROOTS, library
from . import Package, roots

package = Package(
    feature="atempo", patch="avfilter/tempo/ffmpeg.patch", caller="libavfilter/af_atempo",
    roots=roots(ROOTS), library=library,
    native_options=("--enable-filter=atempo",),
)
