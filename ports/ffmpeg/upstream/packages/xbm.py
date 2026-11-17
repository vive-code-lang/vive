from xbm.build import DECODE, ENCODE, library
from . import Package


package = Package('xbm', 'xbm/ffmpeg.patch', 'libavcodec/xbmdec', DECODE, library,
                  ('--enable-decoder=xbm,rawvideo', '--enable-encoder=xbm,rawvideo', '--enable-demuxer=image2,image2pipe,rawvideo',
                   '--enable-muxer=image2pipe,rawvideo,framecrc', '--enable-filter=vflip'),
                  additional_callers=(('libavcodec/xbmenc', ENCODE),))
