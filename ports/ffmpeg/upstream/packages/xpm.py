from xpm.build import ROOTS, library
from . import Package


package = Package('xpm', 'xpm/ffmpeg.patch', 'libavcodec/xpmdec', ROOTS, library,
                  ('--enable-decoder=xpm', '--enable-encoder=rawvideo', '--enable-demuxer=image2,image2pipe',
                   '--enable-muxer=rawvideo,framecrc'))
