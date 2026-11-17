from h26x.hevc_cbs_slice.build import ROOTS, library
from . import Package

package = Package(feature="hevc-cbs-slice", patch="h26x/hevc_cbs_slice/ffmpeg.patch",
                  caller="libavcodec/cbs_h265", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=hevc_metadata,trace_headers",),
                  native_patches=("native-field-width.patch",))
