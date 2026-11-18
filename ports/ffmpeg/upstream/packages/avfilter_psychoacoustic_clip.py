from avfilter.psychoacoustic_clip.build import ROOTS, library
from . import Package, roots

package = Package("psychoacoustic-clip", "avfilter/psychoacoustic_clip/ffmpeg.patch",
                  "libavfilter/af_apsyclip", roots(ROOTS), library, ("--enable-filter=apsyclip",))
