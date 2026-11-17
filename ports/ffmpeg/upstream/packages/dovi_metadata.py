from avutil.dovi_metadata.build import ROOTS, library
from . import Package

package = Package("dovi-metadata", "avutil/dovi_metadata/ffmpeg.patch", "libavutil/dovi_meta", ROOTS, library,
                  ("--enable-decoder=hevc", "--enable-demuxer=mov"))
