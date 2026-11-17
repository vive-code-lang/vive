from avfilter.wavelet_denoise.build import ROOTS, library
from . import Package, roots

package = Package(feature="afwtdn", patch="avfilter/wavelet_denoise/ffmpeg.patch",
                  caller="libavfilter/af_afwtdn", roots=roots(ROOTS), library=library,
                  native_options=("--enable-filter=afwtdn",))
