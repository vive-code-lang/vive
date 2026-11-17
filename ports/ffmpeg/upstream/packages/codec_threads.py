from avcodec.threads.build import FLAGS, ROOTS, library
from . import Package, external_archive

package = Package("codec-threads", "avcodec/threads/ffmpeg.patch", "libavcodec/avcodec",
                  ROOTS["serial"], external_archive(library), FLAGS,
                  additional_callers=(("libavcodec/pthread", ROOTS["admission"]),
                                      ("libavcodec/pthread_slice", ROOTS["slice"])),
                  caller_conditions=(("libavcodec/pthread", "HAVE_THREADS"),
                                     ("libavcodec/pthread_slice", "HAVE_THREADS")))
