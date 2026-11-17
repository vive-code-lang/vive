"""Registered codec-specific packet reconstruction in the Matroska demuxer."""
from matroska.codec_frames.build import ROOTS, library
from . import Package

package = Package("mkv-codec-frames", "matroska/codec_frames/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
