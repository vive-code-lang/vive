from h26x.avc_wait.build import FLAGS, library
from . import Package, external_archive

package = Package("avc-wait", "h26x/avc_wait/ffmpeg.patch", "libavcodec/h264_mb", (),
                  external_archive(library), FLAGS,
                  configured_roots=(("HAVE_THREADS", "avc_wait_references"),))
