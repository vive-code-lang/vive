from rv30_dsp.build import FLAGS, ROOTS, library
from . import Package, external_archive


package = Package("rv30-dsp", "rv30_dsp/ffmpeg.patch", "libavcodec/rv30dsp",
                  ROOTS["thirdpel.vive"], external_archive(library), FLAGS)
