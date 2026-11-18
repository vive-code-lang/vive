"""Registered Matroska content encoding and decompression."""
from matroska.compression.build import ROOTS, library
from . import Package

package = Package("mkv-compression", "matroska/compression/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
