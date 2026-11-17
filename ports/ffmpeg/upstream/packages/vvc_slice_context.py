from h26x.vvc_slice_context.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-slice-context", "h26x/vvc_slice_context/ffmpeg.patch", "libavcodec/vvc/dec",
                  ROOTS, library, FLAGS, native_patches=("native-poc-distance.patch",))
