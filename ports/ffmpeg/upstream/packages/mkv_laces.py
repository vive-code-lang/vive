"""Matroska block lacing in the registered demuxer."""
from matroska.lacing.build import ROOTS, library
from . import Package

package = Package("mkv-laces", "matroska/lacing/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
