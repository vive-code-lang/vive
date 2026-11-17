from snow_decoder.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("snow-decoder", "snow_decoder/ffmpeg.patch", "libavcodec/snowdec",
                  roots(ROOTS), external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/snowdec", "CONFIG_SNOW_DECODER"),))
