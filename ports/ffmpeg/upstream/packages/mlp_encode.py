from mlp.encoder.build import MODULES, library
from . import Package

package = Package(
    "mlp-encode", "mlp/encoder/ffmpeg.patch", "libavcodec/mlpenc",
    tuple(root for roots in MODULES.values() for root in roots), library,
    ("--enable-encoder=mlp,truehd,pcm_s16le,pcm_s32le",
     "--enable-decoder=mlp,truehd,pcm_s16le,pcm_s32le",
     "--enable-demuxer=mlp,truehd,pcm_s16le,pcm_s32le",
     "--enable-muxer=mlp,truehd,pcm_s16le,pcm_s32le", "--enable-parser=mlp"))
