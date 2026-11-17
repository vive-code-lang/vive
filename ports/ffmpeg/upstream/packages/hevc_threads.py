from h26x.hevc_threads.build import CALLBACKS, FLAGS, THREADED, library
from . import Package


package = Package("hevc-threads", "h26x/hevc_threads/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  CALLBACKS, library, FLAGS, configured_roots=tuple(("HAVE_THREADS", root) for root in THREADED))
