"""Registered Matroska QuickTime descriptions and codec-specific video properties."""
from matroska.video_private.build import ROOTS, library
from . import Package

package = Package("mkv-video-private", "matroska/video_private/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
