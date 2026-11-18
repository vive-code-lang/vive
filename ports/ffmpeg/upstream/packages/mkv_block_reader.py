"""Registered Matroska audio, video and subtitle block dispatch."""
from matroska.block_reader.build import ROOTS, library
from . import Package

package = Package("mkv-block-reader", "matroska/block_reader/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
