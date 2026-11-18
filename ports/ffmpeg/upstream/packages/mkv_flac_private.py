"""Legacy Matroska FLAC codec-private metadata and channel-mask tags."""
from matroska.flac_private.build import ROOTS, library
from . import Package

package = Package("mkv-flac-private", "matroska/flac_private/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
