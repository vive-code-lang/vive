"""Conversions between packet and frame side data."""
from avcodec.side_map.build import ROOTS, library
from . import Package

package = Package("codec-side-map", "avcodec/side_map/ffmpeg.patch", "libavcodec/avcodec", ROOTS, library)
