from h26x.vvc_threads.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("vvc-threads", "h26x/vvc_threads/ffmpeg.patch", "libavcodec/vvc/thread",
                  roots(ROOTS), external_archive(library), FLAGS,
                  native_patches=("native-frame-owner.patch",),
                  caller_conditions=(("libavcodec/vvc/thread", "CONFIG_VVC_DECODER"),))
