"""Quantizer search for the native AAC encoder."""
from aac.encoder.twoloop.build import LIBRARY, ROOTS, library
from aac.encoder.twoloop.tests import search
from . import Package

CALLER = "libavcodec/aaccoder"
package = Package(
    "aac-encoder-twoloop", "aac/encoder/twoloop/ffmpeg.patch", CALLER, ROOTS, library,
    observer=search,
    native_options=("--enable-encoder=aac",),
    caller_conditions=((CALLER, "CONFIG_AAC_ENCODER"),),
    co_compiled=((CALLER, LIBRARY),),
)
