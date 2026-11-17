from wma.pro.build import MODULES, library
from . import Package

package = Package("wma-pro", "wma/pro/ffmpeg.patch", "libavcodec/wmaprodec",
    tuple(root for group in MODULES.values() for root in group), library,
    ("--enable-decoder=wmapro,xma1,xma2", "--enable-demuxer=asf,mov,wav,xwma",
     "--enable-encoder=pcm_s16le,pcm_f32le", "--enable-muxer=pcm_s16le,pcm_f32le", "--enable-filter=aresample"))
