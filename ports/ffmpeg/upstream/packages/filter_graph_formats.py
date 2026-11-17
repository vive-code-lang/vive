from avfilter.graph_formats.build import ROOTS, library
from . import Package

package = Package(feature="graph-formats", patch="avfilter/graph_formats/ffmpeg.patch",
                  caller="libavfilter/formats", roots=ROOTS, library=library)
