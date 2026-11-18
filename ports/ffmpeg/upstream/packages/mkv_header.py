"""Document setup, attachment and chapter processing in registered Matroska."""
from matroska.header.build import ROOTS, library
from . import Package

package = Package("mkv-header", "matroska/header/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
