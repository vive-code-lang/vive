"""Public codec configuration queries, including custom codec callbacks."""
from avcodec.capabilities.build import ROOTS, library
from . import Package

package = Package("codec-capabilities", "avcodec/capabilities/ffmpeg.patch", "libavcodec/avcodec", ROOTS, library)
