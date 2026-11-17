from h26x.hevc_filter_schedule.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, native, cc, runtime):
    return build_library(link, runtime.parent, native, cc)


package = Package("hevc-filter-schedule", "h26x/hevc_filter_schedule/ffmpeg.patch", "libavcodec/hevc/filter",
                  ROOTS["schedule.vive"], library, FLAGS)
