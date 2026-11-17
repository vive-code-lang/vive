from h26x.nal_packet.build import ROOTS, library
from . import Package

package = Package(
    feature="nal-packet", patch="h26x/nal_packet/ffmpeg.patch",
    caller="libavcodec/h2645_parse", roots=ROOTS, library=library,
    native_options=("--enable-decoder=h264,hevc,vvc", "--enable-demuxer=h264,hevc,vvc"),
)
