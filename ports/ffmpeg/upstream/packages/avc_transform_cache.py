from h26x.avc_transform_cache.build import PROVIDER, ROOTS
from . import Package, external_archive

# The checked inter schedulers consume sub-transform eligibility within their roots.
package = Package("avc-transform-cache", "h26x/avc_transform_cache/ffmpeg.patch",
                  "libavcodec/h264_cabac", ROOTS[:1], external_archive(PROVIDER.build),
                  ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264"),
                  additional_callers=(("libavcodec/h264_cavlc", ROOTS[:1]),))
