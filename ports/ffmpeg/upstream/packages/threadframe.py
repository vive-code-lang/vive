from avcodec.threadframe.build import FLAGS, THREADED, library
from . import Package, external_archive

package = Package("threadframe", "avcodec/threadframe/ffmpeg.patch", "libavcodec/utils",
                  ("thread_frame_transfer", "thread_frame_release"), external_archive(library), FLAGS,
                  configured_roots=(("!HAVE_THREADS", "thread_frame_direct"),),
                  additional_callers=(("libavcodec/pthread_frame", THREADED),),
                  caller_conditions=(("libavcodec/pthread_frame", "HAVE_THREADS"),))
