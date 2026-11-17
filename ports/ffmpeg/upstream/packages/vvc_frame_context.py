from h26x.vvc_frame_context.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-frame-context", "h26x/vvc_frame_context/ffmpeg.patch", "libavcodec/vvc/dec",
                  ROOTS, library, FLAGS)
