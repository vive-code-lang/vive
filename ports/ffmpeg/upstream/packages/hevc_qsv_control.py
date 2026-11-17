from h26x.hevc_qsv_control.build import ROOTS, library
from . import Package


CALLER = "libavcodec/qsvenc_hevc"
package = Package("hevc-qsv-control", "h26x/hevc_qsv_control/ffmpeg.patch", CALLER, ROOTS,
                  library, (), caller_conditions=((CALLER, "CONFIG_HEVC_QSV_ENCODER"),))
