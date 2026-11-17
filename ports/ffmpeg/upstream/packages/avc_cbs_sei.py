from h26x.avc_cbs_sei.build import ROOTS, library
from . import Package

package = Package(feature="avc-cbs-sei", patch="h26x/avc_cbs_sei/ffmpeg.patch",
                  caller="libavcodec/cbs_h264", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=h264_metadata,trace_headers",))
