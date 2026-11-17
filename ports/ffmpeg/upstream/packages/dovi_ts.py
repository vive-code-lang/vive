from avformat.dovi_ts.build import FLAGS, ROOTS, library
from . import Package

package = Package("dovi-ts", "avformat/dovi_ts/ffmpeg.patch", "libavformat/mpegts", ROOTS, library, FLAGS)
