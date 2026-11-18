"""Matroska subtitle stream descriptors and additional data mapping."""
from matroska.track_metadata.build import ROOTS, library
from . import Package

package = Package("mkv-track-meta", "matroska/track_metadata/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
