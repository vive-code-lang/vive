from avutil.bprint.build import ROOTS, library
from . import Package


package = Package("bprint", "avutil/bprint/ffmpeg.patch", "libavutil/bprint", ROOTS,
                  library, ("--enable-demuxer=data", "--enable-protocol=file"))
