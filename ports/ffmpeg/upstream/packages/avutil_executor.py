from avutil.executor.build import BUCKETS, FLAGS, PUBLIC, WORKER, library
from . import Package, external_archive

package = Package("executor", "avutil/executor/ffmpeg.patch", "libavutil/executor",
                  PUBLIC, external_archive(library), FLAGS,
                  configured_roots=(("HAVE_THREADS", WORKER),),
                  additional_callers=(("libavcodec/executor", BUCKETS),),
                  caller_conditions=(("libavcodec/executor", "CONFIG_VVC_DECODER"),))
