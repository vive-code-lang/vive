from avfilter.decorrelate.build import ROOTS, library
from . import Package

package = Package(feature="decorrelate", patch="avfilter/decorrelate/ffmpeg.patch",
                  caller="libavfilter/af_adecorrelate", roots=ROOTS, library=library,
                  native_options=("--enable-filter=adecorrelate",))
