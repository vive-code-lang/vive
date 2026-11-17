from snow_context.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("snow-context", "snow_context/ffmpeg.patch", "libavcodec/snow",
                  roots(ROOTS), external_archive(library), FLAGS)
