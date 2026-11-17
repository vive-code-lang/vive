from rv34_frames.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("rv34-frames", "rv34_frames/ffmpeg.patch", "libavcodec/rv34",
                  roots(ROOTS), external_archive(library), FLAGS)
