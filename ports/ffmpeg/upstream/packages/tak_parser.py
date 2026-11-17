from tak.parser.build import ROOTS, library
from . import Package

package = Package("tak-parser", "tak/parser/ffmpeg.patch", "libavcodec/tak_parser", ROOTS, library,
                  ("--enable-decoder=tak,pcm_s16le", "--enable-demuxer=tak", "--enable-parser=tak",
                   "--enable-encoder=pcm_s16le,rawvideo", "--enable-muxer=crc,framecrc"))
