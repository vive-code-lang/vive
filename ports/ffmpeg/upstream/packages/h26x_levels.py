from h26x.levels.build import AVC, FLAGS, HEVC, library
from . import Package

package = Package("levels", "h26x/levels/ffmpeg.patch", "libavcodec/h264_levels",
                  AVC, library, FLAGS, additional_callers=(("libavcodec/h265_profile_level", HEVC),))
