from h26x.startcode.build import ARM, CANDIDATE, SCAN, FLAGS, library
from . import Package


package = Package("video-startcode", "h26x/startcode/ffmpeg.patch", "libavcodec/utils", SCAN, library,
                  FLAGS, additional_callers=(("libavcodec/startcode", CANDIDATE),),
                  caller_features=(("libavcodec/startcode", ("ARCH_ARM", "HAVE_ARMV6"), ARM),))
