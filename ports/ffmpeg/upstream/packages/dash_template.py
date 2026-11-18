from avformat.adaptive.dash_template.build import ROOTS, library
from . import Package

package = Package("dash-template", "avformat/adaptive/dash_template/ffmpeg.patch",
                  "libavformat/dash", ROOTS, library, ("--enable-muxer=dash",))
