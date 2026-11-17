from h26x.extradata.build import ROOTS, library
from . import Package

package = Package(feature="h264-extra", patch="h26x/extradata/ffmpeg.patch",
                  caller="libavcodec/h264_parse", roots=ROOTS, library=library,
                  native_options=("--enable-parser=h264", "--enable-decoder=h264",
                                  "--enable-demuxer=h264,mov", "--enable-muxer=rawvideo",
                                  "--enable-encoder=rawvideo"))
