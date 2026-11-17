from snow_motion.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("snow-motion", "snow_motion/ffmpeg.patch", "libavcodec/snow",
                  roots(ROOTS), external_archive(library), FLAGS)
