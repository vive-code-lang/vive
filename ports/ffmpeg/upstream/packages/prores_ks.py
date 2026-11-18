from prores.ks_encoder.build import COMMON_ROOTS, ROOTS, library

from . import Package

package = Package("prores-ks", "prores/ks_encoder/ffmpeg.patch", "libavcodec/proresenc_kostya",
                  ROOTS, library, ("--enable-encoder=prores_ks", "--enable-decoder=prores",),
                  additional_callers=(("libavcodec/proresenc_kostya_common", COMMON_ROOTS),
                                      ("libavcodec/proresdata", ())),
                  native_patches=("ks_common.patch",))
