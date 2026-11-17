from h26x.hevc_sei.build import FLAGS, library
from . import Package

package = Package("hevc-sei", "h26x/hevc_sei/ffmpeg.patch", "libavcodec/hevc/sei",
                  ("hevc_sei_decode",), library, FLAGS)
