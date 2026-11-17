from xwd_images.build import DECODE, ENCODE, PARSER, library
from . import Package

package = Package(
    feature='xwd_images', patch='xwd_images/ffmpeg.patch', caller='libavcodec/xwddec', roots=DECODE, library=library,
    additional_callers=(('libavcodec/xwdenc', ENCODE), ('libavcodec/xwd_parser', PARSER)),
    native_options=('--enable-decoder=xwd', '--enable-encoder=xwd', '--enable-parser=xwd', '--enable-demuxer=image2,image2pipe',
                    '--enable-muxer=image2pipe,rawvideo,framecrc'),
)
