"""Image dimensions, sample aspect ratios, codec buffer alignment and audio views."""
from avcodec.geometry.build import ROOTS, library
from . import Package

package = Package("codec-geometry", "avcodec/geometry/ffmpeg.patch", "libavcodec/utils", ROOTS, library)
