from avfilter.spectral_stats.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(
    feature="spectral_stats", patch="avfilter/spectral_stats/ffmpeg.patch", caller="libavfilter/af_aspectralstats",
    roots=roots(ROOTS), library=library, native_options=(FILTER,),
)
