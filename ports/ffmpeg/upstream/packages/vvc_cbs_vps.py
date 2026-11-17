from h26x.vvc_cbs_vps.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-vps", patch="h26x/vvc_cbs_vps/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_patches=("native-ols-timing.patch",),
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",))
