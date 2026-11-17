from webp.registered.build import ROOTS, library
from . import Package

package = Package(
    feature='webp_decoder', patch='webp/registered/ffmpeg.patch', caller='libavcodec/webp',
    roots=ROOTS, library=library,
    native_options=('--enable-decoder=webp', '--enable-demuxer=image_webp_pipe', '--enable-parser=webp'),
)
