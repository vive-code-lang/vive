from h26x.vvc_dpb_references.build import ROOTS, library
from . import Package

package = Package("vvc-dpb-references", "h26x/vvc_dpb_references/ffmpeg.patch", "libavcodec/vvc/refs", ROOTS, library,
                  native_patches=("../vvc_cbs_references/native-reference-widths.patch",
                                  "../vvc_cbs_pps/native-pps-field-width.patch",
                                  "../vvc_resampling/native-resampling.patch",
                                  "../vvc_dpb/native-current-reference.patch"),
                  native_options=("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc",
                                  "--enable-muxer=framecrc"))
