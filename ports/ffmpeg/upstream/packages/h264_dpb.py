from h26x.avc_dpb.build import FLAGS, GROUPS, library
from . import Package, external_archive, roots

package = Package("avc-dpb", "h26x/avc_dpb/ffmpeg.patch", "libavcodec/h264_refs",
                  roots(GROUPS), external_archive(library), FLAGS)
