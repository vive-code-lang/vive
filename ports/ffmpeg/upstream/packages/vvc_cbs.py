from h26x.vvc_cbs.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs", patch="h26x/vvc_cbs/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata,trace_headers", "--enable-parser=vvc"),
                  native_patches=("native-picture-owner.patch",))
