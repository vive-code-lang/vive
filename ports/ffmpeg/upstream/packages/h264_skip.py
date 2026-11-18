from h26x.avc_skip.build import FLAGS, SKIP, WRITEBACK, library
from . import Package

ROOTS = (*SKIP, *WRITEBACK)
package = Package("avc-skip", "h26x/avc_skip/ffmpeg.patch", "libavcodec/h264_cabac",
                  ROOTS, library, FLAGS, additional_callers=(("libavcodec/h264_cavlc", ROOTS),))
