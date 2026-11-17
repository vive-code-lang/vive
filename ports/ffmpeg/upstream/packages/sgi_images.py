from sgi_images.build import DECODE, ENCODE, library
from . import Package

package = Package(
    feature='sgi_images', patch='sgi_images/ffmpeg.patch', caller='libavcodec/sgidec',
    roots=DECODE, library=library, additional_callers=(('libavcodec/sgienc', ENCODE),),
    native_options=('--enable-decoder=sgi,rawvideo', '--enable-encoder=sgi,rawvideo',
                    '--enable-demuxer=image2,image2pipe,rawvideo', '--enable-muxer=image2pipe,rawvideo,framecrc',
                    '--enable-filter=vflip'),
    native_patches=('native-fixes.patch',),
)
