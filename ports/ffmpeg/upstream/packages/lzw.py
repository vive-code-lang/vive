from lzw.build import library
from . import Package

package = Package(
    feature='lzw', patch='lzw/ffmpeg.patch', caller='libavcodec/lzw',
    roots=('lzw_decode_init', 'lzw_decode', 'lzw_decode_tail'), library=library,
    additional_callers=(('libavcodec/lzwenc', ('lzw_encode_init', 'lzw_encode', 'lzw_encode_flush')),),
    native_options=('--enable-encoder=gif,tiff', '--enable-decoder=gif,tiff', '--enable-parser=gif',
                    '--enable-demuxer=gif,image2,image2pipe,image_tiff_pipe', '--enable-muxer=gif,image2,image2pipe'),
)
