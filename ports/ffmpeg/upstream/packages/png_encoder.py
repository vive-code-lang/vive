from png_images.build import ROOTS, library
from . import Package

package = Package(
    feature='png_encoder', patch='png_images/encoder.patch', caller='libavcodec/pngenc',
    roots=ROOTS, library=library,
    native_options=('--enable-zlib', '--enable-encoder=png,apng', '--enable-decoder=png,apng',
                    '--enable-demuxer=image_png_pipe,apng', '--enable-muxer=image2pipe,apng'),
)
