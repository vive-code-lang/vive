from avutil.tree.build import ROOTS, library
from . import Package


package = Package('avtree', 'avutil/tree/ffmpeg.patch', 'libavutil/tree', ROOTS, library)
