from svq3_prediction.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("svq3-prediction", "svq3_prediction/ffmpeg.patch", "libavcodec/svq3",
                  roots(ROOTS), external_archive(library), FLAGS)
