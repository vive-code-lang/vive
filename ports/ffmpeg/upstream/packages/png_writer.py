from png_images.write.build import ROOTS, library
from . import Package

package = Package(
    feature='png_writer', patch='png_images/write/ffmpeg.patch', caller='libavcodec/pngenc',
    roots=ROOTS, library=library, native_options=('--enable-zlib','--enable-encoder=png,apng'),
)
