from h26x.vvc_decoder.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-decoder", "h26x/vvc_decoder/ffmpeg.patch", "libavcodec/vvc/dec",
                  ROOTS, library, FLAGS, native_patches=("native-queue.patch",))
