"""Frame side-data descriptors, metadata references and array ownership."""
from avutil.side_data.build import ROOTS, library
from . import Package

package = Package("frame-side-data", "avutil/side_data/ffmpeg.patch", "libavutil/side_data",
                  ROOTS, library, ())
