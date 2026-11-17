from h26x.avc_cbs_syntax.build import ROOTS, library
from . import Package

package = Package(feature="avc-cbs-syntax", patch="h26x/avc_cbs_syntax/ffmpeg.patch",
                  caller="libavcodec/cbs_h264", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=h264_metadata,trace_headers",))
