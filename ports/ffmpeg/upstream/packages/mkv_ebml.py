"""The registered Matroska demuxer's streaming EBML number reader."""
from matroska.number.build import ROOTS, library
from . import Package

package = Package("mkv-ebml", "matroska/number/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
