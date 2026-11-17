from h26x.avc_deblock_dir.build import ROOTS, library
from . import Package

package = Package(feature="avc-deblock-dir", patch="h26x/avc_deblock_dir/ffmpeg.patch",
                  caller="libavcodec/h264_loopfilter", roots=ROOTS, library=library,
                  native_options=("--enable-parser=h264", "--enable-decoder=h264",
                                  "--enable-demuxer=h264,mov", "--enable-muxer=framecrc"))
