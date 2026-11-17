from rv34_transform.build import FLAGS, RV, SVQ, library
from . import Package, external_archive


package = Package("rv34-transform", "rv34_transform/ffmpeg.patch", "libavcodec/rv34dsp",
                  RV, external_archive(library), FLAGS, additional_callers=(("libavcodec/svq3", SVQ),))
