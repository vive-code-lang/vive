from aac.usac.build import AC, LPD, SPECTRAL, library, reconstruction
from . import Package


package = Package("usac", "aac/usac/ffmpeg.patch", "libavcodec/aac/aacdec_ac", AC, library,
                  ("--enable-decoder=aac",),
                  native_patches=("usac.patch",),
                  additional_callers=(("libavcodec/aac/aacdec_lpd", LPD),
                                      ("libavcodec/aac/aacdec_usac", SPECTRAL + reconstruction.SPECTRUM
                                       + reconstruction.STEREO)),
                  caller_conditions=(("libavcodec/aac/aacdec_ac", "CONFIG_AAC_DECODER"),
                                     ("libavcodec/aac/aacdec_lpd", "CONFIG_AAC_DECODER")))
