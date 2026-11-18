from vp8.native_header.build import ROOTS, library

from . import Package

package = Package('vp8-native-header', 'vp8/native_header/ffmpeg.patch', 'libavcodec/vp8',
                  ROOTS, library, ('--enable-decoder=vp8', '--enable-demuxer=ivf'))
