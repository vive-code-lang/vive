"""Registered FFmpeg diagnostics, prefixes, repeated lines and terminal colors."""
from avutil.logging.build import ROOTS, library
from . import Package

package = Package("logging", "avutil/logging/ffmpeg.patch", "libavutil/log", ROOTS, library, ())
