from h26x.vvc_resampling.build import INTER, REFS, library
from . import Package

package = Package(feature="vvc-resampling", patch="h26x/vvc_resampling/ffmpeg.patch",
                  caller="libavcodec/vvc/refs", roots=(), library=library,
                  configured_roots=((("CONFIG_LIBVIVE_VVC_RESAMPLING", "!CONFIG_LIBVIVE_VVC_DPB_STORAGE"), REFS[0]),
                                    (("CONFIG_LIBVIVE_VVC_RESAMPLING", "!CONFIG_LIBVIVE_VVC_DPB_REFERENCES"), REFS[1])),
                  additional_callers=(("libavcodec/vvc/inter", INTER),),
                  native_options=("--enable-decoder=vvc",),
                  native_patches=("../vvc_cbs_pps/native-pps-field-width.patch", "native-resampling.patch"))
