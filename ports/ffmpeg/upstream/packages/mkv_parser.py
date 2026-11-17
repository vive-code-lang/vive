"""Registered Matroska EBML parser, level boundaries and stream recovery."""
from matroska.parser.build import ROOTS, library
from . import Package

package = Package("mkv-parser", "matroska/parser/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
