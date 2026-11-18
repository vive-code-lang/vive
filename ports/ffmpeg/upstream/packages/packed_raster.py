from packed_raster.build import CALLERS, library
from . import Package

package = Package(
    feature='packed_raster', patch='packed_raster/ffmpeg.patch', caller=CALLERS[0][0], roots=CALLERS[0][1],
    additional_callers=CALLERS[1:], library=library,
    native_options=('--enable-decoder=ptx,alias_pix,wbmp','--enable-encoder=alias_pix,wbmp',
                    '--enable-demuxer=image2,image2pipe,image2_alias_pix','--enable-muxer=image2,image2pipe,rawvideo,framecrc'),
)
