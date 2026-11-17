"""Codec classifications, names, profiles, buffers, side data and byte encodings."""
from avcodec.utilities.build import ROOTS, library
from . import Package, roots

package = Package("codec-utilities", "avcodec/utilities/ffmpeg.patch", "libavcodec/utils", roots(ROOTS), library)
