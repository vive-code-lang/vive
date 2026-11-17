"""AV1 picture parameters and tile submission for NVIDIA's decoder API."""
from av1.nvdec.build import ROOTS, library
from . import Package


CALLER = "libavcodec/nvdec_av1"
package = Package("av1-nvdec", "av1/nvdec/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-decoder=av1", "--enable-hwaccel=av1_nvdec"),
                  caller_conditions=((CALLER, "CONFIG_AV1_NVDEC_HWACCEL"),))
