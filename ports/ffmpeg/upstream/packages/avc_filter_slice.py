from h26x.avc_filter_slice.build import ROOTS, library
from . import Package

package = Package(feature="avc-filter-slice", patch="h26x/avc_filter_slice/ffmpeg.patch",
                  caller="libavcodec/h264_slice", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264"))
