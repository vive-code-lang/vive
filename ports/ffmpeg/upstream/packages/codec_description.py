"""Human-readable codec descriptions at every FFmpeg log level."""
from avcodec.description.build import ROOTS, library
from . import Package

package = Package("codec-description", "avcodec/description/ffmpeg.patch", "libavcodec/avcodec", ROOTS, library)
