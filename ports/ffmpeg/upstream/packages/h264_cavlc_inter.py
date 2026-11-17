from h26x.avc_cavlc_inter.build import ROOTS, library
from . import Package

package = Package(feature="avc-cavlc-inter", patch="h26x/avc_cavlc_inter/ffmpeg.patch",
                  caller="libavcodec/h264_cavlc", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264"))
