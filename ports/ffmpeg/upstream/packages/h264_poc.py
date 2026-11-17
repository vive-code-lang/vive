from h26x.poc.build import ROOTS, library
from . import Package

package = Package(feature="h264-poc", patch="h26x/poc/ffmpeg.patch",
                  caller="libavcodec/h264_parse", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=h264", "--enable-parser=h264",
                                  "--enable-demuxer=h264", "--enable-encoder=rawvideo",
                                  "--enable-muxer=rawvideo"))
