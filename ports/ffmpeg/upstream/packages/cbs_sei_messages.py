from cbs.sei_messages.build import ROOTS, library
from . import Package

package = Package(feature="cbs-sei-messages", patch="cbs/sei_messages/ffmpeg.patch",
                  caller="libavcodec/cbs_sei", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=h264_metadata,hevc_metadata,vvc_metadata",),
                  native_patches=("native-message-ownership.patch",))
