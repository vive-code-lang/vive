from h26x.vvc_cbs_references.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cbs-references", patch="h26x/vvc_cbs_references/ffmpeg.patch",
                  caller="libavcodec/cbs_h266", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=vvc_metadata",),
                  native_patches=("native-reference-widths.patch",))
