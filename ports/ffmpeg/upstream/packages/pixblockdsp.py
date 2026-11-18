from pixblockdsp.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("pixblockdsp", "pixblockdsp/ffmpeg.patch", "libavcodec/pixblockdsp",
                  roots(ROOTS), external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/pixblockdsp", "CONFIG_PIXBLOCKDSP"),))
