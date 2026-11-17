from h26x.vvc_reference_rows.build import CTU, THREAD, library
from . import Package

package = Package(feature="vvc-reference-rows", patch="h26x/vvc_reference_rows/ffmpeg.patch",
                  caller="libavcodec/vvc/ctu", roots=CTU, library=library,
                  additional_callers=(("libavcodec/vvc/thread", THREAD),),
                  native_options=("--enable-decoder=vvc",),
                  native_patches=("../vvc_cbs_pps/native-pps-field-width.patch",
                                  "../vvc_resampling/native-resampling.patch", "native-reference-rows.patch"))
