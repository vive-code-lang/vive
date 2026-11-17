from snow_encoder.build import FLAGS, ROOTS, LIBRARY, library
from . import Package, external_archive, roots

package = Package("snow-encoder", "snow_encoder/ffmpeg.patch", "libavcodec/snowenc",
                  roots(ROOTS), external_archive(library), FLAGS,
                  co_compiled=(("libavcodec/snowenc", LIBRARY),),
                  caller_conditions=(("libavcodec/snowenc", "CONFIG_SNOW_ENCODER"),))
