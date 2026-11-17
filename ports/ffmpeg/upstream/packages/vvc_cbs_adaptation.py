from h26x.vvc_cbs_adaptation.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-adaptation", patch="h26x/vvc_cbs_adaptation/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",))
