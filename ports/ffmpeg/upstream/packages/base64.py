from avutil.base64.build import ROOTS, library
from . import Package


package = Package("base64", "avutil/base64/ffmpeg.patch", "libavutil/base64", ROOTS,
                  library, ("--enable-protocol=data,file,pipe", "--enable-demuxer=data",
                            "--enable-muxer=data"))
