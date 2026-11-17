from avutil.tx_maps.build import ROOTS, library
from . import Package

package = Package("tx-maps", "avutil/tx_maps/ffmpeg.patch", "libavutil/tx", ROOTS, library)
