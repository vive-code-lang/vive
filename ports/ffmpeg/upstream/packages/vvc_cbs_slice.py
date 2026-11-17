from h26x.vvc_cbs_slice.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-slice", patch="h26x/vvc_cbs_slice/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata",),
                  native_patches=("native-slice-geometry.patch",))
