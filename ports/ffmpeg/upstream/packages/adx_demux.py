from avformat.adx.build import ROOTS, library
from . import Package

package = Package("adx-demux", "avformat/adx/ffmpeg.patch", "libavformat/adxdec", ROOTS, library,
                  native_options=("--enable-demuxer=adx",),
                  caller_conditions=(("libavformat/adxdec", "CONFIG_ADX_DEMUXER"),))
