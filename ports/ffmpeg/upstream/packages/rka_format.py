from rka.format.build import ROOTS, library
from . import Package

package = Package("rka-format", "rka/format/ffmpeg.patch", "libavformat/rka", ROOTS, library,
                  ("--enable-demuxer=rka", "--enable-decoder=rka", "--enable-protocol=file,pipe,md5",
                   "--enable-encoder=pcm_s16le", "--enable-muxer=pcm_s16le,framecrc", "--enable-filter=aresample"))
