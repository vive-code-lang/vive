from cbs.sei_syntax.build import ROOTS, library
from . import Package

package = Package(feature="cbs-sei-syntax", patch="cbs/sei_syntax/ffmpeg.patch",
                  caller="libavcodec/cbs_sei", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=h264_metadata,hevc_metadata,vvc_metadata,trace_headers",))
