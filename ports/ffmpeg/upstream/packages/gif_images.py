from gif_images.build import DECODER_ROOTS, ENCODER_ROOTS, library
from . import Package

package = Package(
    feature='gif_images', patch='gif_images/ffmpeg.patch', caller='libavcodec/gif',
    roots=ENCODER_ROOTS, library=library,
    additional_callers=(('libavcodec/gifdec', DECODER_ROOTS),),
    native_options=('--enable-encoder=gif', '--enable-decoder=gif', '--enable-demuxer=gif',
                    '--enable-muxer=gif', '--enable-parser=gif'),
)
