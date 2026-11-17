from h26x.vvc_cbs_sps.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-sps", patch="h26x/vvc_cbs_sps/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",))
