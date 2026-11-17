from aac.encoder.stereo.build import ROOTS, library
from . import Package

package = Package("aac-encoder-stereo", "aac/encoder/stereo/ffmpeg.patch", "libavcodec/aaccoder", ROOTS[:3],
                  library, ("--enable-encoder=aac",), additional_callers=(("libavcodec/aacenc", ("aacms_apply",)),))
