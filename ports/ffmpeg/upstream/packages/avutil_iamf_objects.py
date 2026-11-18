from avutil.iamf_objects.build import ROOTS, library
from . import Package


package = Package("iamf-objects", "avutil/iamf_objects/ffmpeg.patch", "libavutil/iamf", ROOTS, library,
                  ("--enable-muxer=iamf", "--enable-demuxer=iamf"))
