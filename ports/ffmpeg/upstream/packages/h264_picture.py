from h26x.avc_picture.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("avc-picture", "h26x/avc_picture/ffmpeg.patch", "libavcodec/h264_picture",
                  roots(ROOTS), external_archive(library), FLAGS)
