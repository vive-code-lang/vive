"""Registered public libavutil channel names and channel-layout operations."""
from avutil.channel_layout.build import ROOTS, library
from . import Package

package = Package("channels", "avutil/channel_layout/ffmpeg.patch",
                  "libavutil/channel_layout", ROOTS, library, ())
