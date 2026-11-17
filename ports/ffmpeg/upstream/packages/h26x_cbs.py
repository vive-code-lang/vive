from h26x.cbs.build import ROOTS, library
from . import Package

package = Package(feature="h26x-cbs", patch="h26x/cbs/ffmpeg.patch",
                  caller="libavcodec/cbs_h2645", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=h264_metadata,hevc_metadata,vvc_metadata,trace_headers",),
                  native_patches=("../../cbs/sei_messages/native-message-ownership.patch", "native-hevc-layers.patch"))
