from mlp.decoder.build import FLAGS, ROOTS, library
from . import Package, external_archive


package = Package("mlp-decode", "mlp/decoder/ffmpeg.patch", "libavcodec/mlpdec",
                  ROOTS, external_archive(library), FLAGS)
