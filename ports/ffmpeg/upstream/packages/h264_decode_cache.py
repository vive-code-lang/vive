from h26x.avc_decode_cache.build import FLAGS, ROOTS, library
from . import Package

package = Package("avc-decode-cache", "h26x/avc_decode_cache/ffmpeg.patch",
                  "libavcodec/h264_cabac", ROOTS, library, FLAGS,
                  additional_callers=(("libavcodec/h264_cavlc", ROOTS),))
