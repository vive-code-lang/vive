from h26x.avc_decoder.build import FLAGS, GROUPS, library
from . import Package, external_archive, roots

package = Package("avc-decoder", "h26x/avc_decoder/ffmpeg.patch", "libavcodec/h264dec",
                  roots(GROUPS), external_archive(library), FLAGS)
