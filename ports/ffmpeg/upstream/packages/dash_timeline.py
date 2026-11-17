from avformat.adaptive.dash_timeline.build import ROOTS, library
from . import Package

package = Package("dash-timeline", "avformat/adaptive/dash_timeline/ffmpeg.patch",
                  "libavformat/dashdec", ROOTS, library,
                  caller_conditions=(("libavformat/dashdec", "CONFIG_DASH_DEMUXER"),))
