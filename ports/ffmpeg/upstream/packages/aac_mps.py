from aac.usac.mps.build import FLAGS, ROOTS, library
from . import Package

package = Package("aac-mps", "aac/usac/mps/ffmpeg.patch", "libavcodec/aac/aacdec_usac_mps212",
                  ROOTS, library, FLAGS, caller_conditions=(("libavcodec/aac/aacdec_usac_mps212", "CONFIG_AAC_DECODER"),))
