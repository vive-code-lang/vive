from avfilter.bs2b.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="bs2b", patch="avfilter/bs2b/ffmpeg.patch",
                  caller="libavfilter/af_bs2b", roots=roots(ROOTS), library=library,
                  native_options=(FILTER,), caller_conditions=(("libavfilter/af_bs2b", "CONFIG_BS2B_FILTER"),),
                  stock_pkgconfig=(("--enable-libbs2b", "libbs2b"),))
