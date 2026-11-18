"""Configuration-dependent codec registration, iteration and encoder/decoder selection."""
from avcodec.codecs.build import ROOTS, library
from . import Package

package = Package("codec-selection", "avcodec/codecs/ffmpeg.patch", "libavcodec/allcodecs", ROOTS, library)
