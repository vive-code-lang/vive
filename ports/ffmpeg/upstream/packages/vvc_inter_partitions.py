from h26x.vvc_inter_partitions.build import FLAGS, ROOTS, library
from . import Package, external_archive

package = Package("vvc-inter-partitions", "h26x/vvc_inter_partitions/ffmpeg.patch", "libavcodec/vvc/inter",
                  tuple(name for group in ROOTS.values() for name in group), external_archive(library), FLAGS)
