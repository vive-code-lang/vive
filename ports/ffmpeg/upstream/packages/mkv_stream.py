"""The registered Matroska stream, cluster and packet lifecycle."""
from matroska.stream.build import ROOTS, library
from . import Package

package = Package("mkv-stream", "matroska/stream/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
