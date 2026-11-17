"""Register the Surface Apple Lossless encoder in libavcodec."""
from alac.encoder.build import ROOTS, library
from . import Package

package = Package(
    "alac-encode", "alac/encoder/registered.patch", "libavcodec/alacenc",
    tuple(root for roots in ROOTS.values() for root in roots), library,
    ("--enable-encoder=alac,pcm_s16le,pcm_s24le,pcm_s32le",
     "--enable-decoder=alac,pcm_s16le,pcm_s24le,pcm_s32le",
     "--enable-demuxer=mov,caf,matroska,pcm_s16le,pcm_s24le,pcm_s32le",
     "--enable-muxer=mov,caf,matroska,pcm_s16le,pcm_s24le,pcm_s32le",
     "--enable-filter=aformat,aresample"))
