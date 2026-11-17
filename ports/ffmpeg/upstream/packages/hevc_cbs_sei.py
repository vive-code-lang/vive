from h26x.hevc_cbs_sei.build import ROOTS, library
from . import Package

package = Package(feature="hevc-cbs-sei", patch="h26x/hevc_cbs_sei/ffmpeg.patch",
                  caller="libavcodec/cbs_h265", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=hevc_metadata,trace_headers",),
                  native_patches=("native-timing-count.patch", "native-display-width.patch"))
