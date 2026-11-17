"""Registered pixel descriptor, format negotiation and component image-line APIs."""
from avutil.pixdesc.build import ROOTS, library
from . import Package

package = Package("pixdesc", "avutil/pixdesc/ffmpeg.patch", "libavutil/pixdesc", ROOTS, library)
