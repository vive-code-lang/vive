from avformat.adaptive.dash_segments.build import ROOTS, library
from . import Package

package = Package("dash-segments", "avformat/adaptive/dash_segments/ffmpeg.patch",
                  "libavformat/dashenc", ROOTS, library, ("--enable-muxer=dash",))
