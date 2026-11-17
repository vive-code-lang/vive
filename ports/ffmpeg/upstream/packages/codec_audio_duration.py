"""Codec sample widths, PCM mappings, packet duration and coded bitrate."""
from avcodec.audio_duration.build import ROOTS, library
from . import Package

package = Package("codec-audio-duration", "avcodec/audio_duration/ffmpeg.patch", "libavcodec/utils", ROOTS, library)
