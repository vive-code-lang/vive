from h26x.hevc_qsv_header.build import FLAGS, ROOTS, library
from . import Package


CALLER = "libavcodec/qsvenc_hevc"
package = Package("hevc-qsv-header", "h26x/hevc_qsv_header/ffmpeg.patch", CALLER, ROOTS,
                  library, FLAGS, caller_conditions=((CALLER, "CONFIG_HEVC_QSV_ENCODER"),))
