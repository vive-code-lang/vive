"""Blocking queues used by FFmpeg's scheduler and FIFO muxer."""
from avutil.threadmessage.build import ROOTS, library
from . import Package

package = Package("threadmessage", "avutil/threadmessage/ffmpeg.patch", "libavutil/threadmessage",
                  ROOTS, library, ())
