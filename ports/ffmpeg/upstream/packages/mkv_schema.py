"""The registered Matroska EBML schema walker, defaults and owned-field lifetime."""
from matroska.schema.build import ROOTS, library
from . import Package

package = Package("mkv-schema", "matroska/schema/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
