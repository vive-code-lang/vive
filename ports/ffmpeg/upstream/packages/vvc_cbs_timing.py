from h26x.vvc_cbs_timing.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-timing", patch="h26x/vvc_cbs_timing/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata,trace_headers",),
                  native_patches=("native-vcl-hrd.patch", "native-dpb-latency.patch"))
