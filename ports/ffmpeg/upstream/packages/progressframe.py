from avcodec.progressframe.build import FLAGS, ROOTS, library
from . import Package, external_archive

package = Package("progressframe", "avcodec/progressframe/ffmpeg.patch", "libavcodec/decode", ROOTS["pool"],
                  external_archive(library), FLAGS,
                  additional_callers=(("libavcodec/threadprogress", ROOTS["signal"]),))
