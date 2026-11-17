"""Matroska packet queue and frame buffer acquisition in the registered demuxer."""
from matroska.blocks.build import ROOTS, library
from . import Package

package = Package("mkv-blocks", "matroska/blocks/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
