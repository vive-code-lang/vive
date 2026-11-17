from h26x.vvc_frame_output.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-frame-output", "h26x/vvc_frame_output/ffmpeg.patch", "libavcodec/vvc/dec",
                  ROOTS, library, FLAGS)
