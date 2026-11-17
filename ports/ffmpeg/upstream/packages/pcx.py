from pcx.build import DECODE, ENCODE, library
from . import Package

package = Package(
    feature='pcx', patch='pcx/ffmpeg.patch', caller='libavcodec/pcx', roots=DECODE, library=library,
    additional_callers=(('libavcodec/pcxenc', ENCODE),),
    native_options=('--enable-decoder=pcx', '--enable-encoder=pcx', '--enable-demuxer=image2,image2pipe',
                    '--enable-muxer=image2pipe,rawvideo,framecrc'),
)
