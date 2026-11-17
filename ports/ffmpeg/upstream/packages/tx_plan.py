from avutil.tx_plan.build import ROOTS, library
from . import Package

package = Package("tx-plan", "avutil/tx_plan/ffmpeg.patch", "libavutil/tx", ROOTS, library)
