from h26x.hevc_cbs_ps.build import ROOTS, library
from . import Package

package = Package(feature="hevc-cbs-ps", patch="h26x/hevc_cbs_ps/ffmpeg.patch",
                  caller="libavcodec/cbs_h265", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=hevc_metadata,trace_headers",))
