from avutil.slicethread.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("slicethread", "avutil/slicethread/ffmpeg.patch", "libavutil/slicethread",
                  roots(ROOTS), external_archive(library), FLAGS,
                  caller_conditions=(("libavutil/slicethread", "HAVE_THREADS"),))
