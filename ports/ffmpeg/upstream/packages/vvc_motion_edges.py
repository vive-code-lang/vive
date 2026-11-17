from h26x.vvc_motion_edges.build import FLAGS, ROOTS, library
from . import Package

package = Package("vvc-motion-edges", "h26x/vvc_motion_edges/ffmpeg.patch",
                  "libavcodec/vvc/inter", ROOTS, library, FLAGS)
