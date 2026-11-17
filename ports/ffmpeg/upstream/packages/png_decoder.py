from png_images.decode.build import ROOTS, library
from . import Package

package = Package(
    feature='png_decoder', patch='png_images/decode/ffmpeg.patch', caller='libavcodec/pngdec',
    roots=ROOTS, library=library, native_options=('--enable-zlib', '--enable-decoder=png,apng',
        '--enable-demuxer=image_png_pipe,apng', '--enable-parser=png'),
)
