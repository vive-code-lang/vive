"""Registered Matroska SeekHead resolution and deferred cue index construction."""
from matroska.seekhead.build import ROOTS, library
from . import Package

package = Package("mkv-seekhead", "matroska/seekhead/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
