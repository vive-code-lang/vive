from aac.encoder.build import ROOTS, library
from . import Package

package = Package("aac-encoder", "aac/encoder/ffmpeg.patch", "libavcodec/aacenc", ROOTS, library,
                  ("--enable-encoder=aac", "--enable-decoder=aac,pcm_s16le", "--enable-parser=aac",
                   "--enable-muxer=adts,wav", "--enable-demuxer=aac,wav",
                   "--enable-filter=aresample,aformat"))
