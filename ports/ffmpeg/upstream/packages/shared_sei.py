from h26x.shared_sei.build import FLAGS, ROOTS, library
from . import Package

package = Package("shared-sei", "h26x/shared_sei/ffmpeg.patch", "libavcodec/h2645_sei",
                  ROOTS, library, FLAGS)
