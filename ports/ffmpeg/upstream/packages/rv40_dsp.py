from rv40_dsp.build import FLAGS, ROOTS, library
from . import Package, external_archive


package = Package("rv40-dsp", "rv40_dsp/ffmpeg.patch", "libavcodec/rv40dsp",
                  ROOTS["pixels.vive"], external_archive(library), FLAGS)
