from h26x.raw_probe.build import AVC, WIDE, MPEG, VC1, H261, H263, M4V, FLAGS, library
from . import Package


package = Package("raw-probe", "h26x/raw_probe/ffmpeg.patch", "libavformat/h264dec",
                  AVC, library, FLAGS, additional_callers=(("libavformat/hevcdec", WIDE),
                                                          ("libavformat/vvcdec", WIDE),
                                                          ("libavformat/mpegvideodec", MPEG),
                                                          ("libavformat/vc1dec", VC1),
                                                          ("libavformat/h261dec", H261),
                                                          ("libavformat/h263dec", H263),
                                                          ("libavformat/m4vdec", M4V)))
