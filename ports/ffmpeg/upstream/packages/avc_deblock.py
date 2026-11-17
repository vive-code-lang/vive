from h26x.avc_deblock.build import ROOTS, library
from . import Package

package = Package(feature="avc-deblock", patch="h26x/avc_deblock/ffmpeg.patch",
                  caller="libavcodec/h264_loopfilter", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264"))
