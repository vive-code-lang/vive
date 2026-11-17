"""Codec context classes, option catalogs, allocation and release."""
from avcodec.options.build import ROOTS, library
from . import Package

package = Package("codec-options", "avcodec/options/ffmpeg.patch", "libavcodec/options", ROOTS, library)
