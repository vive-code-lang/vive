from sunrast.build import DECODE, ENCODE, library
from . import Package

package = Package(
    feature='sunrast', patch='sunrast/ffmpeg.patch', caller='libavcodec/sunrast', roots=DECODE, library=library,
    additional_callers=(('libavcodec/sunrastenc', ENCODE),),
    native_options=('--enable-decoder=sunrast', '--enable-encoder=sunrast', '--enable-demuxer=image2,image2pipe',
                    '--enable-muxer=image2pipe,rawvideo,framecrc'),
    native_patches=('native-fixes.patch',),
)
