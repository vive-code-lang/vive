from h26x.avc_ps.build import FLAGS, GROUPS, library
from . import Package

package = Package("avc-ps", "h26x/avc_ps/ffmpeg.patch", "libavcodec/h264_ps",
                  tuple(name for roots in GROUPS.values() for name in roots), library, FLAGS)
