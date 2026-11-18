"""Codec descriptor lookup, iteration, media types and profile constants."""
from avcodec.registry.build import ROOTS, library
from . import Package

package = Package("codec-registry", "avcodec/registry/ffmpeg.patch", "libavcodec/codec_desc", ROOTS, library,
                  additional_callers=(("libavcodec/profiles", ()),))
