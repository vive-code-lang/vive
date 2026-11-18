"""Tag keys, language variants and UID resolution in registered Matroska."""
from matroska.tags.build import ROOTS, library
from . import Package

package = Package("mkv-tags", "matroska/tags/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
