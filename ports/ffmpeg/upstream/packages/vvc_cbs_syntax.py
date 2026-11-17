from h26x.vvc_cbs_syntax.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-syntax", patch="h26x/vvc_cbs_syntax/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",))
