"""Codec context admission, reopen, flush, frame delivery and teardown."""
from avcodec.lifecycle.build import ROOTS, library
from . import Package

package = Package("codec-lifecycle", "avcodec/lifecycle/ffmpeg.patch", "libavcodec/avcodec", ROOTS, library)
