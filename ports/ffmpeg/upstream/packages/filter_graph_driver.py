from avfilter.graph_driver.build import ROOTS, library
from . import Package

package = Package("graph-driver", "avfilter/graph_driver/ffmpeg.patch", "libavfilter/avfiltergraph",
                  ROOTS, library)
