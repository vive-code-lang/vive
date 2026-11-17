from h26x.vvc_cbs_pps.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-pps", patch="h26x/vvc_cbs_pps/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_patches=("native-pps-field-width.patch", "native-pps-tile-delta.patch"),
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",))
