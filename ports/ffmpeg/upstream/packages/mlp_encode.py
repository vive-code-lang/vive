from mlp.encoder.build import SIGNALS, library
from . import Package

package = Package(
    "mlp-encode", "mlp/encoder/ffmpeg.patch", "libavcodec/mlpenc",
    (*SIGNALS, "mlp_choose_offsets"), library,
    ("--enable-encoder=mlp,truehd,pcm_s16le,pcm_s32le",
     "--enable-decoder=mlp,truehd,pcm_s16le,pcm_s32le",
     "--enable-demuxer=mlp,truehd,pcm_s16le,pcm_s32le",
     "--enable-muxer=mlp,truehd,pcm_s16le,pcm_s32le", "--enable-parser=mlp"))
