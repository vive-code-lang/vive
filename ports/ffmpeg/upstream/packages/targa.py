from targa.build import DECODE, ENCODE, Y216, library
from . import Package

package = Package(
    feature='targa', patch='targa/ffmpeg.patch', caller='libavcodec/targa', roots=DECODE, library=library,
    additional_callers=(('libavcodec/targaenc', ENCODE), ('libavcodec/targa_y216dec', Y216)),
    native_options=('--enable-decoder=targa,targa_y216', '--enable-encoder=targa',
                    '--enable-demuxer=image2,image2pipe', '--enable-muxer=image2pipe,rawvideo,framecrc'),
)
