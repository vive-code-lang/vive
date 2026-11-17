from h26x.h274.build import FLAGS, GROUPS, library
from . import Package, external_archive, roots

package = Package("h274", "h26x/h274/ffmpeg.patch", "libavcodec/h274", roots(GROUPS),
                  external_archive(library), FLAGS)
