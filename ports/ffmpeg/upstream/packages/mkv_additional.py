from matroska.additional.build import ROOTS, library
from . import Package

package = Package(feature="mkv-additional", patch="matroska/additional/ffmpeg.patch",
                  caller="libavformat/matroskadec", roots=ROOTS, library=library,
                  native_options=("--enable-demuxer=matroska",), native_patches=("native-lcevc.patch",))
