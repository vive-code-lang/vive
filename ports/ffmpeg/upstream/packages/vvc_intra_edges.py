from h26x.vvc_intra_edges.build import FLAGS, ROOTS, library
from . import Package

package = Package("vvc-intra-edges", "h26x/vvc_intra_edges/ffmpeg.patch",
                  "libavcodec/vvc/dsp", ROOTS, library, FLAGS)
