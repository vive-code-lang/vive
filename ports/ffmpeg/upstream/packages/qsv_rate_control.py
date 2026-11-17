from qsv.rate_control.build import ROOTS, library
from . import Package


CALLER = "libavcodec/qsvenc"
package = Package("qsv-rate", "qsv/rate_control/ffmpeg.patch", CALLER, ROOTS, library, (),
                  caller_conditions=((CALLER, "CONFIG_QSVENC"),))
