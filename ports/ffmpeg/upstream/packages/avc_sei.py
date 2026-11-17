from h26x.avc_sei.build import FLAGS, GROUPS, library
from . import Package

package = Package("avc-sei", "h26x/avc_sei/ffmpeg.patch", "libavcodec/h264_sei",
                  tuple(name for roots in GROUPS.values() for name in roots), library, FLAGS)
