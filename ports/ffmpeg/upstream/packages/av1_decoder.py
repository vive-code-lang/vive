"""The registered AV1 decoder, including its hardware callback protocol."""
from av1.decoder_build import ROOTS, VIDEOTOOLBOX, library
from . import Package


package = Package("av1-decoder", "av1/decoder.patch", "libavcodec/av1dec", ROOTS, library,
                  ("--enable-decoder=av1", "--enable-parser=av1", "--enable-demuxer=av1,obu,ivf"),
                  additional_callers=(("libavcodec/videotoolbox_av1", VIDEOTOOLBOX),
                                      ("libavcodec/av1_levels", ("av1_guess_level",))),
                  caller_conditions=(("libavcodec/videotoolbox_av1", "CONFIG_AV1_VIDEOTOOLBOX_HWACCEL"),
                                     *(("libavcodec/av1_levels", f"CONFIG_AV1_{hw}_ENCODER")
                                       for hw in ("D3D12VA", "VAAPI", "VULKAN"))))
