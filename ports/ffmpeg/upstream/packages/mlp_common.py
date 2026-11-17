from mlp.common.build import HEADER, SUMS, library
from . import Package

package = Package("mlp-common", "mlp/common/ffmpeg.patch", "libavcodec/mlp", SUMS, library,
                  ("--enable-decoder=mlp,truehd,pcm_s16le,pcm_s24le", "--enable-encoder=mlp,truehd,pcm_s16le",
                   "--enable-demuxer=mlp,truehd", "--enable-muxer=mlp,truehd,pcm_s16le,framecrc,crc",
                   "--enable-protocol=md5", "--enable-muxer=pcm_s32le", "--enable-parser=mlp"),
                  additional_callers=(("libavcodec/mlp_parse", HEADER),))
