from h26x.vvc_cbs_picture.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-picture", patch="h26x/vvc_cbs_picture/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_patches=("native-picture-widths.patch",),
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",))
