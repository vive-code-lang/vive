from avfilter.surround.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(
    feature="surround", patch="avfilter/surround/ffmpeg.patch",
    caller="libavfilter/af_surround", roots=roots(ROOTS),
    library=library, native_options=(FILTERS,),
)
