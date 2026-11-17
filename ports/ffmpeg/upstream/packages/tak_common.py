from tak.common.build import ROOTS, library
from . import Package

package = Package("tak-common", "tak/common/ffmpeg.patch", "libavcodec/tak", ROOTS, library,
                  ("--enable-decoder=tak,pcm_s16le", "--enable-demuxer=tak", "--enable-parser=tak",
                   "--enable-encoder=pcm_s16le,rawvideo", "--enable-muxer=crc,framecrc"))
