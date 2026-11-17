from h26x.vvc_intra_transform.build import FLAGS, ROOTS, library
from . import Package, external_archive

package = Package("vvc-reconstruction-transform", "h26x/vvc_intra_transform/ffmpeg.patch",
                  "libavcodec/vvc/intra", tuple(name for names in ROOTS.values() for name in names),
                  external_archive(library), FLAGS)
