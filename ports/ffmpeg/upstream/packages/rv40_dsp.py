from rv40_dsp.build import FLAGS, ROOTS, library
from . import Package, external_archive


package = Package("rv40-dsp", "rv40_dsp/ffmpeg.patch", "libavcodec/rv40dsp",
                  tuple(root for group in ROOTS.values() for root in group), external_archive(library), FLAGS)
