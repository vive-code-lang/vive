"""Quantizer search for the native AAC encoder."""
from aac.encoder.twoloop.build import LIBRARY, ROOTS, library
from aac.encoder.twoloop.tests.search import focused, replay
from . import Package

CALLER = "libavcodec/aaccoder"
package = Package(
    "aac-encoder-twoloop", "aac/encoder/twoloop/ffmpeg.patch", CALLER, ROOTS, library,
    focused=focused, replay=replay,
    native_options=("--enable-encoder=aac",),
    caller_conditions=((CALLER, "CONFIG_AAC_ENCODER"),),
    co_compiled=((CALLER, LIBRARY),),
)
