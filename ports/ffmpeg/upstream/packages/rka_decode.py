from rka.decoder.build import ROOTS, library
from . import Package

package = Package("rka-decode", "rka/decoder/ffmpeg.patch", "libavcodec/rka", ROOTS, library,
                  ("--enable-decoder=rka", "--enable-demuxer=rka", "--enable-encoder=pcm_s16le",
                   "--enable-muxer=pcm_s16le,framecrc", "--enable-filter=aresample"))
