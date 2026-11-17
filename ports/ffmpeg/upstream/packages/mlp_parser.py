from mlp.parser.build import ROOTS, library
from . import Package

package = Package("mlp-parser", "mlp/parser/ffmpeg.patch", "libavcodec/mlp_parser", ROOTS, library,
                  ("--enable-decoder=mlp,truehd,pcm_s16le", "--enable-demuxer=mlp,truehd", "--enable-protocol=md5", "--enable-muxer=pcm_s32le", "--enable-parser=mlp",
                   "--enable-encoder=pcm_s16le,rawvideo", "--enable-muxer=crc,framecrc"))
