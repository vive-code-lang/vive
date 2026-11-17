from bsf.codec_metadata.build import FILTERS, library, roots
from . import Package

callers = tuple(("libavcodec/bsf/" + codec + "_metadata", roots(codec)) for codec in FILTERS)
package = Package(feature="codec-metadata", patch="bsf/codec_metadata/ffmpeg.patch",
                  caller=callers[0][0], roots=callers[0][1], additional_callers=callers[1:],
                  library=library, native_patches=("apv-registration.patch",),
                  native_options=("--enable-bsf=" + ",".join(codec + "_metadata" for codec in FILTERS),))
