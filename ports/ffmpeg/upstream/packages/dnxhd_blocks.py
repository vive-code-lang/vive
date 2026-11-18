from dnxhd.blocks.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("dnxhd-blocks", "dnxhd/blocks/ffmpeg.patch", "libavcodec/dnxhdenc",
                  roots(ROOTS), external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/dnxhdenc", "CONFIG_DNXHD_ENCODER"),))
