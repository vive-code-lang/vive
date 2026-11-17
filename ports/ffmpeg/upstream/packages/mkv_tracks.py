"""Registered Matroska track admission, timing, stream setup and codec dispatch."""
from matroska.tracks.build import ROOTS, library
from . import Package

package = Package("mkv-tracks", "matroska/tracks/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
