from aac.encoder.psy.build import FLAGS, ROOTS, library
from . import Package

package = Package("aac-encoder-psy", "aac/encoder/psy/ffmpeg.patch", "libavcodec/aacpsy", ROOTS, library, FLAGS)
