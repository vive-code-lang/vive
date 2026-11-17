"""The registered Matroska demuxer's streaming EBML number reader."""
from matroska.number.build import ROOT, library
from . import Package

package = Package("mkv-ebml", "matroska/number/ffmpeg.patch", "libavformat/matroskadec",
                  (ROOT,), library, ("--enable-demuxer=matroska",))
