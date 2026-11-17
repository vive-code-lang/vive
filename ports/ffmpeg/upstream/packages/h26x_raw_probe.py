from h26x.raw_probe.build import AVC, WIDE, FLAGS, library
from . import Package


package = Package("raw-probe", "h26x/raw_probe/ffmpeg.patch", "libavformat/h264dec",
                  AVC, library, FLAGS, additional_callers=(("libavformat/hevcdec", WIDE),
                                                          ("libavformat/vvcdec", WIDE)))
