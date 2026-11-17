from h26x.nal_headers.build import LIB
from . import Package, external_archive

package = Package(
    feature="nal-headers", patch="h26x/nal_headers/ffmpeg.patch",
    caller="libavcodec/h2645_parse", roots=("h26x_header",),
    library=external_archive(LIB.build),
    native_options=("--enable-decoder=h264,hevc,vvc", "--enable-demuxer=h264,hevc,vvc"),
)
